import Supplement.BinaryForm.Basis

/-!
# Binary models with a nonzero untwisted norm

A nonzero norm value is used to normalize the quadratic polynomial.
The conclusion covers split and anisotropic planes together.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.BinaryForm
open Subgroup Module
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

open Polar
variable {O : Model K V} {T : Type v} [Group T] [Finite V]

theorem normalize (dim : finrank K V = 2) (h : ∀ a, O.s.σ a = a)
    (u : ∃ x, O.N x ≠ 0) :
    ∃ (C : (K × K) ≃ₗ[K] V) (c d m : K), c ≠ 0 ∧ m ≠ 0 ∧
      ∀ v, O.N v = m * refineForm C c d v v := by
  obtain ⟨x,k⟩ := u
  have nx : x ≠ 0 := by
    intro e
    have a := O.homogeneous 0 x
    rw [zero_smul,←e,mul_zero,zero_mul] at a
    exact k a
  obtain ⟨y,ny,l⟩ := choose_second dim nx O
  obtain ⟨b,n,p⟩ := cross h k l
  obtain ⟨C,r⟩ := basis dim nx ny
  refine ⟨C,b / O.N x,O.N y / O.N x,O.N x,div_ne_zero n k,k,?_⟩
  intro v
  obtain ⟨⟨a,t⟩,rfl⟩ := C.surjective v
  rw [refineForm,C.symm_apply_apply,r,p]
  simp only [upper]
  field_simp

theorem orthogonal (dim : finrank K V = 2) (h : ∀ a, O.s.σ a = a)
    (u : ∃ x, O.N x ≠ 0) (e : T ≃* Projectivization (fullGroup O)) :
    ¬ Diagonal.Nonabelian T := by
  obtain ⟨C,c,d,m,n,z,t⟩ := normalize dim h u
  have a : ⁅fullGroup O,fullGroup O⁆ ≤ oriented C c d := by
    apply preserves C c d n
    intro g k v
    apply mul_left_cancel₀ z
    rw [←t,←t]
    unfold Model.N
    rw [k.2 v,k.1 v v]
  exact no_nonabelian e fun _ b _ l => commutes C c d n (a b) (a l)

end QIso.Supplement.BinaryForm
