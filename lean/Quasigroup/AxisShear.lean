import Quasigroup.AxisAction
import Quasigroup.RectOperator

/-! The left block element and the inverse right block element
give forward parameter operators on every rectangular root. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Module
universe u v w d
variable {I : Type v} {B : I → Type w} [∀ i, AddCommGroup (B i)]
  {i j k l : I}

open Gluing.Patch
variable {K : Type d} [Field K] [∀ i, Module K (B i)] {G : Type u} [Group G]
    [DistribMulAction G (Blocks B)]

variable {a b : Shape} {s t : G}

namespace Axis
variable (S : Axis K B i a s) (T : Axis K B j b t) (R : Roots K B G) (h : i ≠ j)
    (X : B j →ₗ[K] B i)

theorem left :
    R.root i j h (S.A.comp X) * s = s * R.root i j h X := by
  apply R.ext
  intro x
  rw [mul_smul,mul_smul,R.act,R.act,smul_add,S.on_single,S.outside _ _ h.symm]
  rfl

theorem right :
    R.root i j h (X.comp T.A) * t⁻¹ = t⁻¹ * R.root i j h X := by
  rw [eq_inv_mul_iff_mul_eq,←mul_assoc,mul_inv_eq_iff_eq_mul]
  apply R.ext
  intro x
  rw [mul_smul,mul_smul,R.act,R.act,smul_add,T.off h.symm,T.at_block]
  rfl

def shear (S : Axis K B i a s) (T : Axis K B j b t) (R : Roots K B G) (h : i ≠ j) :
    Shear (R.σ h) a b s t⁻¹ where
  A := post (B j) S.A
  B := pre (B i) T.A
  left := post_ann _ S.ann
  right := pre_ann _ T.ann
  first X := S.left R h X
  second X := T.right R h X

end Axis
end QIso.BlockTest
