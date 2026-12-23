import Quasigroup.PositionScanUnits
import Quasigroup.PrimeCutsExponent

/-! Relate the ceiling to the outer logarithm, with one constant for all admissible choices of the scale. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open PrimeCuts Clifford
universe u
variable {d z L B c W x t h n : ℕ}
set_option maxHeartbeats 830000
variable {ε : ℝ} {K C : ℕ}

theorem unit_log (big : 2 ≤ n) (lp : 0 < L) (sm : ε ≤ FlagRun.σ) :
    (units (L*costLog n):ℝ) ≤ 8*(L:ℝ)^2*(Real.logb 2 n)^((2:ℝ)-ε) := by
  let y := Real.logb 2 n
  let t : ℝ := 2-FlagRun.σ
  have yp : 1 ≤ y := Entropy.Window.lg_ge big
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast lp
  have g : (costLog n:ℝ) ≤ 2*y := (cost_upper (by omega)).trans
    (by change 1+y ≤ 2*y; linarith)
  have dp : 1 ≤ ((L*costLog n:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos lp (show 0 < costLog n from Nat.succ_pos _)
  have tp : 0 ≤ t := by norm_num [t,FlagRun.σ]
  have a := Real.one_le_rpow dp tp
  have b : (units (L*costLog n):ℝ) ≤ 2*((L*costLog n:ℕ):ℝ)^t := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ ((L*costLog n:ℕ):ℝ)^t by positivity)
    change (⌈((L*costLog n:ℕ):ℝ)^t⌉₊:ℝ) ≤ _
    linarith
  have yp' : 0 < y := by linarith
  calc
    _ ≤ _ := b
    _ ≤ 2*(2*L*y)^t := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow (by positivity) _ tp
      rw [Nat.cast_mul,mul_assoc,mul_left_comm]
      exact mul_le_mul_of_nonneg_left g (by positivity)
    _ = 2*((2*L:ℝ)^t * y^t) := by rw [Real.mul_rpow (by positivity) yp'.le]
    _ ≤ 2*((2*L:ℝ)^((2:ℝ)) * y^((2:ℝ)-ε)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [t,FlagRun.σ]))
        (Real.rpow_le_rpow_of_exponent_le yp (by unfold t;linarith)) (by positivity) (by positivity))
        (by norm_num)
    _ = _ := by rw [Real.rpow_two]; unfold y; ring

end QIso.PositionScan

