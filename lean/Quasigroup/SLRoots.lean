import Quasigroup.SLCoordinates
import Mathlib.LinearAlgebra.Matrix.CharP

/-! Every off-diagonal rectangular shear belongs to the full
special linear group. Its pth power is one, so its determinant
is one by injectivity of Frobenius. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Standard
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
  {J : I → Type w} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {i j : I}

attribute [local instance] action

variable {p : ℕ} [Fact p.Prime] [char : CharP K p]
include char in
omit [Fintype I] in
theorem square_det {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {A : Matrix N N K} (sq : A*A = 0) : (1+A).det = 1 := by
  have h : A^p = 0 := by
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
    rw [e,pow_add,pow_two,sq,zero_mul]
  apply frobenius_inj K p
  change (1+A).det^p = (1:K)^p
  rw [←det_pow,add_pow_char_of_commute p (Commute.one_left _),h,one_pow,
    add_zero,det_one,one_pow]

variable (X : Part K J j →ₗ[K] Part K J i)
def rectangle : Matrix (Sigma J) (Sigma J) K :=
  Matrix.toLin'.symm (((rearrange K J).symm.toLinearMap.comp (LinearMap.single K (Part K J) i)).comp
    (X.comp ((LinearMap.proj j).comp (rearrange K J).toLinearMap)))

theorem rectangle_eval (x : Sigma J → K) :
    rectangle X *ᵥ x = (rearrange K J).symm (Pi.single i (X (rearrange K J x j))) := by
  rw [← Matrix.toLin'_apply,rectangle,LinearEquiv.apply_symm_apply]
  rfl

theorem nilpotent (h : i ≠ j) : rectangle X * rectangle X = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro r
  rw [← mulVec_mulVec,rectangle_eval,rectangle_eval,LinearEquiv.apply_symm_apply,
    Pi.single_eq_of_ne h.symm,map_zero,Pi.single_zero,map_zero,zero_mulVec]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [∀ i, Nonempty (J i)]
def shear (h : i ≠ j) (X : Part K J j →ₗ[K] Part K J i) : GroupOf K J :=
  letI : Nonempty (Sigma J) := ⟨⟨i,Classical.arbitrary (J i)⟩⟩
  ⟨1+rectangle X,square_det (p := p) (nilpotent X h)⟩

theorem shear_act (h : i ≠ j) (v : Space K J) :
    shear p h X • v = v + Pi.single i (X (v j)) := by
  rw [acts]
  change rearrange K J ((1+rectangle X) *ᵥ _) = _
  rw [add_mulVec,one_mulVec,rectangle_eval,LinearEquiv.apply_symm_apply,map_add,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end QIso.BlockTest.Standard
