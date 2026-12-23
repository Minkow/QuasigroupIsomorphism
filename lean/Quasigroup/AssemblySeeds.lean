import Quasigroup.AssemblyRows

/-! The exact input rows, not the order of a splitting search, determine the transported generator set. -/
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
variable (M : ∀ i, Finset (A →+ (V i →+ ZMod (p i))))
  (N : ∀ i, Finset (U →+ (W i →+ ZMod (p i))))

theorem image_rule {X : Type u} {Y : Type s} {F : Finset X} {G : Finset Y}
    (a : X ≃ Y) (v : ∀ x, x ∈ F ↔ a x ∈ G) : G = F.image a := by
  ext y
  obtain ⟨x,rfl⟩ := a.surjective y
  rw [← v x,mem_image]
  exact ⟨fun u => ⟨x,u,rfl⟩,fun ⟨_,h,e⟩ => a.injective e ▸ h⟩

variable (pair : ∀ i, Paired a (out p b i) (M i) (N i))
include h pair
omit [DecidableEq I] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, Module (ZMod (p i)) (W i)] in
theorem raw_move : raw f p N = (raw e p M).image (castForm a) := by
  apply image_rule (castForm a).toEquiv
  intro X
  rw [raw,raw,mem_biUnion,mem_biUnion]
  exact exists_congr fun i => and_congr_right fun _ =>
    lane_move e p f a b h M N i (pair i) X

omit [DecidableEq I] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, Module (ZMod (p i)) (W i)] in
theorem seed_move : seeds f p N = (seeds e p M).image (castForm a) := by
  rw [seeds,seeds,raw_move e p f a b h M N pair,image_union,image_image,image_image]
  congr 1

end QIso.Assembly

