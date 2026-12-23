import Quasigroup.ForecastDetect

/-! Every point on a chosen slot has a well-defined image in the corresponding target list. Equality of slot indices does not require equal ambient types. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Assembly Energy
variable {A : Type s} [AddCommGroup A] [Fintype A]
  {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
  (a : A ≃+ (∀ i, V i)) (p : I → ℕ)
  [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable {n : ℕ} [NeZero n] (U : Finset (A →+ ZMod n))
variable {B : Type t} [AddCommGroup B] {W : I → Type u}
  [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)] (b : B ≃+ (∀ i, W i))
  (E : A ≃+ B) (F : ∀ i, V i ≃+ W i) {m : ℕ} [NeZero m] (z : n = m)
  (h : Aligned a b E F)

theorem pushed {X : Type s} {Y : Type t} {R : Type u} {S : Type w}
    (e : X ≃ Y) (g : R ≃ S) {P : Finset X} {Q : Finset Y} (v : carries e P Q)
    (f : X → R) (k : Y → S) (w : ∀ x, k (e x) = g (f x)) :
    carries g (P.image f) (Q.image k) := by
  intro y
  constructor
  · intro u
    obtain ⟨b,j,l⟩ := mem_image.mp u
    obtain ⟨x,rfl⟩ := e.surjective b
    rw [w] at l
    exact mem_image.mpr ⟨_,(v _).mp j,g.injective l⟩
  intro u
  obtain ⟨x,j,rfl⟩ := mem_image.mp u
  exact mem_image.mpr ⟨e x,(v _).mpr j,w x⟩

include h in
omit [Fintype I] [Fintype A] [∀ i, Fintype (V i)] in
theorem readings_move {N : Finset (B →+ ZMod m)}
    (pair : Cluster.Paired E (ZMod.ringEquivCongr z).toAddEquiv U N) (i : I) :
    carries (out p F i).toEquiv (readings a p U i) (readings b p N i) :=
  pushed (Cluster.act E _).toEquiv _ (fun L => (pair L).symm)
    (atSlot a p i) (atSlot b p i) (slot_move a p b E F z h i)

include h in
omit [DecidableEq I] [Fintype A] [∀ i, Fintype (V i)]
  [∀ i, Module (ZMod (p i)) (V i)] [∀ i, Module (ZMod (p i)) (W i)] in
theorem family_move (M : ∀ i, Finset (A →+ (V i →+ ZMod (p i))))
    (N : ∀ i, Finset (B →+ (W i →+ ZMod (p i))))
    (pair : ∀ i, Cluster.Paired E (out p F i) (M i) (N i)) :
    Reindex.Aligned E (Assembly.group a p M) (Assembly.group b p N) := by
  have v : Assembly.group b p N =
      (Assembly.group a p M).map (castForm E).toAddMonoidHom := by
    rw [Assembly.group,Assembly.group,seed_move a p b E F h M N pair,
      AddMonoidHom.map_closure,coe_image]
    rfl
  intro X
  rw [v,AddSubgroup.mem_map_equiv]
  rfl

end QIso.Forecast

