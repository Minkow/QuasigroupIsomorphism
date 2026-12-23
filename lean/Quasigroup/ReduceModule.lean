import Quasigroup.MultiplicityRing

/-! Either the kernel or the image of a singular module endomorphism
has at most half the dimension. Both are invariant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixModule
open Module
universe u v w
variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
    {W : Type w} [AddCommGroup W] [Module K W] (ρ : A →ₐ[K] End K W)

def Stable (S : Submodule K W) := ∀ a : A, ∀ x ∈ S, ρ a x ∈ S

def subaction (S : Submodule K W) (h : Stable ρ S) : A →ₐ[K] End K S where
  toFun a := (ρ a).restrict (h a)
  map_one' := by
    ext x
    exact LinearMap.congr_fun (map_one ρ) x.val
  map_zero' := by
    ext x
    exact LinearMap.congr_fun (map_zero ρ) x.val
  map_mul' := by
    intro a b
    ext x
    exact LinearMap.congr_fun (map_mul ρ a b) x.val
  map_add' := by
    intro a b
    ext x
    exact LinearMap.congr_fun (map_add ρ a b) x.val
  commutes' := by
    intro r
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (algebraMap K A r) x.val = r • x.val
    rw [ρ.commutes,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply]

variable (f : commutant ρ)

theorem image_stable : Stable ρ (LinearMap.range f.val) := by
  rintro a _ ⟨x,rfl⟩
  exact ⟨ρ a x,LinearMap.congr_fun (((tests ρ f).mp f.property a).symm) x⟩

theorem kernel_stable : Stable ρ (LinearMap.ker f.val) := by
  intro a x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← End.mul_apply,← (tests ρ f).mp f.property a,End.mul_apply,hx,map_zero]

def shorter : Submodule K W :=
  if finrank K (LinearMap.range f.val) ≤ finrank K (LinearMap.ker f.val)
    then LinearMap.range f.val else LinearMap.ker f.val

theorem stable : Stable ρ (shorter ρ f) := by
  unfold shorter
  split
  · exact image_stable _ _
  exact kernel_stable _ _

variable [Finite W]

theorem finite_commutant : Finite ↥(commutant ρ) := by
  apply Finite.of_injective (fun x : commutant ρ => (x.val : W → W))
  exact fun _ _ e => Subtype.ext (LinearMap.ext (congrFun e))

theorem half : 2*finrank K (shorter ρ f) ≤ finrank K W := by
  letI : FiniteDimensional K W := Module.Finite.of_finite
  have t := f.val.finrank_range_add_finrank_ker
  unfold shorter
  by_cases h : finrank K (LinearMap.range f.val) ≤ finrank K (LinearMap.ker f.val)
  · rw [if_pos h]
    omega
  rw [if_neg h]
  omega

theorem smaller (ne : f ≠ 0) (bad : ¬IsUnit f) : Nontrivial ↥(shorter ρ f) := by
  letI := finite_commutant ρ
  unfold shorter
  split
  · exact Submodule.nontrivial_iff_ne_bot.mpr (fun h => ne (Subtype.ext (LinearMap.range_eq_bot.mp h)))
  apply Submodule.nontrivial_iff_ne_bot.mpr
  intro e
  have t := (End.isUnit_iff _).mpr (Finite.injective_iff_bijective.mp (LinearMap.ker_eq_bot.mp e))
  exact bad (CommutativeScan.reflects (f := (commutant ρ).val.toRingHom.toMonoidHom)
    Subtype.val_injective t)

end QIso.MatrixModule
