import Quasigroup.SignedPairingMove

/-! Every required off-diagonal move is a linear isometry. Inversion negates its parameter even with a nontrivial involution. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable (s : Shape K) (d e : Side) (n : i ≠ j) (x : K)

include n in
theorem form_move (v w : V I K) :
    s.form (push s d i (atom e j x) v) (push s d i (atom e j x) w) = s.form v w := by
  rw [paired_move s d e i j x v,s.form_add,s.form_add,atom_left,atom_left,
    twin_left _ _ _ n,twin_right _ _ _ n,paired_move,s.add_form,s.add_form,
    atom_right,atom_right,mul_comm (s.star x) (twin s e j w),mul_comm x (twin s d i w),
    s.star_mul,s.star_mul,s.star_star]
  ring

include n in
theorem undo_move (v : V I K) :
    push s d i (atom e j (-x)) (push s d i (atom e j x) v) = v := by
  rw [paired_move,twin_left _ _ _ n,twin_right _ _ _ n,paired_move,map_neg,neg_mul,neg_mul,
    map_neg,map_neg]
  abel

theorem smul_move (t : K) (v : V I K) :
    push s d i (atom e j x) (t • v) = t • push s d i (atom e j x) v := by
  have a (d : Side) (i : I) : twin s d i (t • v) = t * twin s d i v := by
    change sign s d * row (opp d) i (t • v) = t * (sign s d * row (opp d) i v)
    rw [row_smul,mul_left_comm]
  rw [paired_move,paired_move,smul_add,smul_add,atom_smul,atom_smul,a,a,
    mul_left_comm (s.star x) t,mul_left_comm x t]

def moveAut : V I K ≃ₗ[K] V I K where
  toFun := push s d i (atom e j x)
  invFun := push s d i (atom e j (-x))
  left_inv := undo_move s d e n x
  right_inv v := by simpa only [neg_neg] using undo_move s d e n (-x) v
  map_add' := map_add _
  map_smul' := smul_move s d e x

end QIso.Signed
