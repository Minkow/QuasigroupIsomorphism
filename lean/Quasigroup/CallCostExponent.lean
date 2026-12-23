import Quasigroup.CallCostInstance
import Quasigroup.PositionScanExtended

/-! Multiply the residual allowance by the single-solve reserve. The new coefficient is independent of every input-dependent rank, index and presentation degree. -/
noncomputable section
set_option autoImplicit false
namespace QIso.CallCost
open PositionScan
open PrimeCuts Clifford
universe u
variable {d z L B c W x t h n : ℕ}
set_option maxHeartbeats 830000
variable {ε : ℝ} {K C : ℕ}


def constant (L c : ℕ) : ℝ := extra L c + 112*8*(L:ℝ)^2

theorem multiply {G : Type u} (o : Receipt G) (d z L : ℕ) :
    o.allowance (ratePerDigit d z L) ≤
      o.allowance (2^(2*L*d^2/z))*2^(112*units (L*d)) := by
  unfold ratePerDigit Receipt.allowance
  rw [Nat.add_mul (o.terminal + o.digits),←Nat.mul_assoc o.digits]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _

theorem amplified {G : Type u} (o : Receipt G)
    (big : 2 ≤ n) (lp : 0 < L) (sm : ε < margin C)
    (given : (o.allowance (2^(2*L*costLog n^2/tableZ n ε)):ℝ) ≤
      2^(extra L c*(Real.logb 2 n)^((2:ℝ)-ε))) :
    (o.allowance (ratePerDigit (costLog n) (tableZ n ε) L):ℝ) ≤
      2^(constant L c*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  have e := unit_log big lp (sm.le.trans ((narrow C).trans
    (show τ ≤ FlagRun.σ by norm_num [τ,FlagRun.σ])))
  apply (Nat.cast_le (α := ℝ) |>.mpr (multiply o (costLog n) (tableZ n ε) L)).trans
  rw [Nat.cast_mul,Nat.cast_pow,← Real.rpow_natCast,Nat.cast_ofNat,constant,add_mul]
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul given ?_ (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg 112)).trans_eq (by push_cast; ring)

end QIso.CallCost

