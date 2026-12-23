import Quasigroup.AxisScaleGap

/-! Use the actual rank inequality of each retained panel. The factor B cancels, independently of the number of components. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open AxisPlace AxisHold PrimeCuts
universe u v w
variable {d z B r l a m : ℕ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 15000
set_option synthInstance.maxHeartbeats 205000

namespace Window
variable (w : Window d z B)
include w

theorem capacity (ratio : B*d^2*10 ≤ m^2*allowance B z) :
    3*degree d z ≤ 4*m := by
  have h : d^2 ≤ (16*z*m)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < B*10 from Nat.mul_pos w.pos (by decide))
    unfold allowance at ratio
    convert ratio using 1 <;> ring
  have a : d ≤ 16*z*m := by
    by_contra! h'
    exact (Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0)).not_ge h
  have u : copies d z*256 ≤ 16*m := by
    apply Nat.le_of_mul_le_mul_right _ w.positive
    refine le_trans (le_of_eq (by ring : copies d z*256*z = copies d z*(256*z))) ?_
    exact upper.trans (a.trans_eq (by ring))
  unfold degree
  omega

theorem ample (bound : l ≤ 2^(2*z)) : Ample (degree d z) l d (copies d z) (bits z) := by
  have sz := w.wide
  have lg := w.large
  unfold degree bits
  refine ⟨w.recover.trans ?_,bound.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    by omega,by omega⟩
  nlinarith [Nat.zero_le (z*copies d z)]

theorem lift_cost : 6*d ≤ 12*bits z*copies d z := by
  unfold bits
  exact (Nat.mul_le_mul_left 6 w.recover).trans_eq (by ring)

end Window

end QIso.AxisScale

