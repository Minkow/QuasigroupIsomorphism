import Quasigroup.AxisScaleWindow
import Quasigroup.FibreScaleOrder

/-! Recover the larger order coefficient from the existing numerical conditions. Matrix volume and the local index parameter keep their original values. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Clifford PrimeCuts
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 18200
set_option synthInstance.maxHeartbeats 307000

theorem size_log (hz : 1 ≤ z) (floor : z^15 ≤ d) (low : Real.logb 2 d ≤ 1+z) :
    costLog (z^8*d^2) ≤ 1 + 10*(1+z) := by
  have h := (Nat.le_self_pow (by decide : 15 ≠ 0) z).trans floor
  have e := log_monotone (show z^8*d^2 ≤ d^10 from
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 8)).trans_eq (by ring))
  refine e.trans ?_
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (cost_upper (Nat.pow_pos (hz.trans h))).trans ?_
  rw [Nat.cast_pow,Real.logb_pow]
  push_cast
  linarith

theorem rank (w : Window d z (z^8)) (low : Real.logb 2 d ≤ 1+z) :
    (16*costLog (z^8*d^2)+43)*z ≤ d := by
  have e := size_log w.positive w.floor low
  have h : 16*costLog (z^8*d^2)+43 ≤ z^2 := by nlinarith [w.many]
  exact (Nat.mul_le_mul_right z h).trans ((Nat.pow_succ _ 2).symm.le.trans
    ((Nat.pow_le_pow_right w.positive (by decide : 3 ≤ 15)).trans w.floor))

theorem wide (w : Window d z (z^8)) :
    256*(allowance (z^8) z + 1)^3 < z^8*d^2 := by
  have t : allowance (z^8) z + 1 ≤ 2561*z^10 := by
    unfold allowance
    nlinarith [Nat.one_le_pow 10 z w.positive]
  have v : 256*2561^3 < z^8 :=
    (by decide : 256*2561^3 < 100^8).trans_le (Nat.pow_le_pow_left (by have := w.many; omega) _)
  calc
    _ ≤ 256*(2561*z^10)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _)
    _ = 256*2561^3*(z^15)^2 := by ring
    _ < z^8*(z^15)^2 := Nat.mul_lt_mul_of_pos_right v (Nat.pow_pos (Nat.pow_pos w.positive))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w.floor _)

end QIso.AxisScale

