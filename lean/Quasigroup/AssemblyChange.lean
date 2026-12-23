import Quasigroup.AssemblyAction

/-! Covariance for the projection of a frequency, for supported lifts, and for every input-output block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts
universe u v w s t i j
variable {A : Type u} [AddCommGroup A] {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (e : A ≃+ (∀ i, V i))
variable (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
open Cluster
variable {U : Type s} [AddCommGroup U] {W : I → Type t}
  [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
  (f : U ≃+ (∀ i, W i))
  (a : A ≃+ U) (b : ∀ i, V i ≃+ W i)
variable (h : Aligned e f a b)

def out (i : I) := act (b i) (AddEquiv.refl (ZMod (p i)))

omit [Fintype I] [DecidableEq I] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, Module (ZMod (p i)) (W i)] in
theorem out_at (i : I) (χ : V i →+ ZMod (p i)) (x : V i) :
    out p b i χ (b i x) = χ x := Cluster.square _ _ _ _

include h
omit [Fintype I] in
theorem cast_P (i : I) (χ : Dual A) :
    P f p i (dual a χ) = out p b i (P e p i χ) := by
  ext y
  obtain ⟨x,rfl⟩ := (b i).surjective y
  rw [out_at]
  apply primitive_inj
  rw [P_eval,← put_at e f a b h,dual_at,P_eval]

omit [Fintype I] [DecidableEq I] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, Module (ZMod (p i)) (W i)] in
theorem cast_lift (i : I) (L : A →+ (V i →+ ZMod (p i))) :
    castForm a (lift e p i L) = lift f p i (act a (out p b i) L) := by
  ext u v
  obtain ⟨x,rfl⟩ := a.surjective u
  obtain ⟨y,rfl⟩ := a.surjective v
  rw [cast_at]
  change primitive _ (L x (get e i y)) = primitive _ (act a (out p b i) L (a x) (get f i (a y)))
  rw [Cluster.square,h,out_at]

omit [Fintype I] in
theorem cast_entry (i j : I) (F : Form A) :
    entry f p i j (castForm a F) = act (b j) (out p b i) (entry e p i j F) := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := (b j).surjective y
  rw [Cluster.square]
  change P f p i (act a (dual a) F (put f j (b j x))) = _
  rw [← put_at e f a b h,Cluster.square,cast_P e p f a b h]
  rfl

end QIso.Assembly

