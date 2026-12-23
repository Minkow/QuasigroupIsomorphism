import Quasigroup.CallCostExponent

/-! Absorb the sum of the original charge, matrix calls and internal counters into the same exponent, at an explicit extra cost in the coefficient. -/
noncomputable section
set_option autoImplicit false
namespace QIso.DigitTrace
open CallCost
open PositionScan
open PrimeCuts Clifford
universe u
variable {d z L B c W x t h n : ℕ}
set_option maxHeartbeats 830000
variable {ε : ℝ} {K C : ℕ}


def coefficient (L c : ℕ) : ℝ := CallCost.constant L c + 23*8*(L:ℝ)^2

theorem scaled {x y : ℕ} (big : 2 ≤ n) (lp : 0 < L) (sm : ε < margin C)
    (paid : (x:ℝ) ≤ 2^(CallCost.constant L c*(Real.logb 2 n)^((2:ℝ)-ε)))
    (bound : y ≤ x*2^(23*units (L*costLog n))) :
    (y:ℝ) ≤ 2^(coefficient L c*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  have e := unit_log big lp (sm.le.trans ((narrow C).trans
    (show τ ≤ FlagRun.σ by norm_num [τ,FlagRun.σ])))
  apply (Nat.cast_le (α := ℝ) |>.mpr bound).trans
  rw [Nat.cast_mul,Nat.cast_pow,← Real.rpow_natCast,Nat.cast_ofNat,coefficient,add_mul]
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul paid ?_ (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg 23)).trans_eq (by push_cast; ring)

end QIso.DigitTrace

