import Supplement.BinaryForm.Orientation
import Supplement.ProjectiveLaw

/-!
# The derived group of binary isometries is abelian
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.BinaryForm
open Subgroup Module
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

variable (C : (K × K) ≃ₗ[K] V) (c d : K) {J : Subgroup (V ≃ₗ[K] V)}

def refineForm (x y : V) : K := upper c d (C.symm x) (C.symm y)

def oriented : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | ∀ x y, refineForm C c d (g x) (g y) = refineForm C c d x y}
  one_mem' _ _ := rfl
  mul_mem' {g h} a b x y := (a (h x) (h y)).trans (b x y)
  inv_mem' {g} a x y := by simpa using (a (g.symm x) (g.symm y)).symm

def coords (g : V ≃ₗ[K] V) := (C.trans g).trans C.symm

theorem apply_coords (g : V ≃ₗ[K] V) (v : K × K) :
    C (coords C g v) = g (C v) := C.apply_symm_apply _

theorem preserves (nz : c ≠ 0) (k : ∀ g ∈ J, ∀ x,
    refineForm C c d (g x) (g x) = refineForm C c d x x) : ⁅J,J⁆ ≤ oriented C c d := by
  have l (g) (u : g ∈ J) (v : K × K) : upper c d (coords C g v) (coords C g v) =
      upper c d v v := by
    simpa only [refineForm,C.symm_apply_apply] using k g u (C v)
  apply commutator_le.mpr
  intro g u h v x y
  obtain ⟨a,rfl⟩ := (h*g).surjective x
  obtain ⟨b,rfl⟩ := (h*g).surjective y
  have r : ⁅g,h⁆ * (h*g) = g*h := by simp [commutatorElement_def,mul_assoc]
  rw [←LinearEquiv.mul_apply,←LinearEquiv.mul_apply,r]
  obtain ⟨s,rfl⟩ := C.surjective a
  obtain ⟨t,rfl⟩ := C.surjective b
  have q := commute_change nz _ _ (l g u) (l h v) s t
  simp only [coords,LinearEquiv.trans_apply,C.apply_symm_apply] at q
  exact q

theorem commutes (nz : c ≠ 0) {g h : V ≃ₗ[K] V}
    (a : g ∈ oriented C c d) (b : h ∈ oriented C c d) : g*h = h*g := by
  have t (g) (m : g ∈ oriented C c d) (x y) :
      upper c d (coords C g x) (coords C g y) = upper c d x y := by
    simpa only [refineForm,C.symm_apply_apply] using m (C x) (C y)
  ext x
  obtain ⟨v,rfl⟩ := C.surjective x
  have l := congrArg C (abelian nz _ _ (t g a) (t h b) v)
  rwa [apply_coords,apply_coords,apply_coords,apply_coords] at l

theorem no_nonabelian {T : Type v} [Group T] (e : T ≃* Projectivization J)
    (a : ∀ g ∈ (⁅J,J⁆ : Subgroup (V ≃ₗ[K] V)), ∀ h ∈ (⁅J,J⁆ : Subgroup (V ≃ₗ[K] V)),
      g*h = h*g) : ¬ Diagonal.Nonabelian T := by
  rintro ⟨g,h,n⟩
  apply n
  apply e.injective
  rw [map_mul,map_mul]
  let π := QuotientGroup.mk' (center (Derived J))
  obtain ⟨x,u⟩ := QuotientGroup.mk'_surjective (center (Derived J)) (e g)
  obtain ⟨y,w⟩ := QuotientGroup.mk'_surjective (center (Derived J)) (e h)
  rw [←u,←w,←map_mul,←map_mul]
  exact congrArg π (show x*y = y*x from Subtype.ext (a _ x.property _ y.property))

end QIso.Supplement.BinaryForm
