import Quasigroup.PositionScanAudit
import Quasigroup.PositionScanExpansion
import Quasigroup.PositionScanPriced

/-! A second index bound for solving the digit equations. The terminal terms are charged just once. No exponent depends on the number of digits. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open PrimeCuts Clifford
universe u
variable {d z L B c W x t h n : ℕ}
set_option maxHeartbeats 830000
variable {ε : ℝ} {K C : ℕ}

def extra (L c : ℕ) := coefficient L c+16*(L:ℝ)+1

theorem expansion_bound (big : 2 ≤ n) (lp : 0 < L) (sm : ε < margin C)
    (setup : PrimeCuts.Uniform K C c L n ε)
    (v : t ≤ 2^(exponent L c (costLog n) (tableZ n ε) +
        2*L*costLog n^2/tableZ n ε + 1)) :
    (t:ℝ) ≤ 2^(extra L c*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  have y := Real.one_le_rpow (Entropy.Window.lg_ge big)
    (show (0:ℝ) ≤ 2-ε from sub_nonneg.mpr
      (sm.le.trans ((narrow C).trans (by norm_num [τ]))))
  have a := Nat.cast_le (α := ℝ) |>.mpr v
  rw [Nat.cast_pow,← Real.rpow_natCast,Nat.cast_ofNat] at a
  apply a.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,extra,add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add (real_bound big lp sm setup) setup.exponent_bound) y

end QIso.PositionScan

