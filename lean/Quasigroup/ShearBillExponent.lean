import Quasigroup.ShearBillNumeric
import Quasigroup.PositionScanExtended

/-! Translate the integer account to the original table order using a coefficient independent of all growing parameters. -/
noncomputable section
set_option autoImplicit false
namespace QIso.ShearBill
open PositionScan PrimeCuts Clifford DigitTrace CallCost
variable {n d z L c t a b h x y : ℕ}
set_option maxHeartbeats 1700000

variable {ε : ℝ} {K C : ℕ}

def coefficient (L c : ℕ) : ℝ := PositionScan.extra L c + 137*8*(L:ℝ)^2

theorem scaled (big : 2 ≤ n) (lp : 0 < L) (sm : ε < margin C)
    (setup : PrimeCuts.Uniform K C c L n ε)
    (r : FlagRun.Room (L*costLog n) (FlagRun.size (L*costLog n)))
    (actual : a ≤ available (L*costLog n)*t)
    (old : t+b ≤ 2^(exponent L c (costLog n) (tableZ n ε)))
    (p : Log (a+b) (prices (costLog n) (tableZ n ε) L)) :
    (total t p : ℝ) ≤ 2^(coefficient L c*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  have e := unit_log big lp (sm.le.trans ((narrow C).trans
    (show τ ≤ FlagRun.σ by norm_num [τ,FlagRun.σ])))
  have h := expansion_bound big lp sm setup le_rfl
  apply (Nat.cast_le (α := ℝ) |>.mpr (numeric r actual old p)).trans
  rw [Nat.cast_mul,coefficient,add_mul,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul h ?_ (by positivity) (by positivity)
  rw [Nat.cast_pow,← Real.rpow_natCast,Nat.cast_ofNat]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg 137)).trans_eq (by push_cast; ring)

end QIso.ShearBill

