import Quasigroup.PositionScanLog
import Quasigroup.PositionScanSquare
import Quasigroup.PositionScanTariff
import Quasigroup.PrimeCutsUniform

/-! The total count exponent is one branch exponent plus one tariff exponent. No per-branch factor depending on the index occurs inside the tariff. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open PrimeCuts Clifford
universe u
variable {d z L B c W x t h n : ℕ}
set_option maxHeartbeats 830000
variable {ε : ℝ} {K C : ℕ}

def exponent (L c d z : ℕ) :=
  2*L*d^2/z + (Factors.Common.exponent c+30)*units (L*d)

def coefficient (L c : ℕ) : ℝ :=
  16*(L:ℝ) + (Factors.Common.exponent c+30:ℝ)*8*(L:ℝ)^2

theorem num (P : Parameters c d z L B) (win : Space d z L B W) :
    2^(2*L*d^2/z)*(tariff (L*d) c (2^(height L B W d z)) + B*d^2) ≤
      2^(exponent L c d z) := by
  rw [exponent,pow_add]
  exact Nat.mul_le_mul_left _ (per_group c (positive P) (height_control P win) (small_mass P))

theorem real_bound (big : 2 ≤ n) (lp : 0 < L) (sm : ε < margin C)
    (setup : PrimeCuts.Uniform K C c L n ε) :
    (exponent L c (costLog n) (tableZ n ε):ℝ) ≤
      coefficient L c*(Real.logb 2 n)^((2:ℝ)-ε) := by
  have u := unit_log big lp (sm.le.trans ((narrow C).trans
    (show τ ≤ FlagRun.σ by norm_num [τ,FlagRun.σ])))
  rw [exponent,Nat.cast_add,Nat.cast_mul]
  apply le_trans (add_le_add setup.exponent_bound (mul_le_mul_of_nonneg_left u (by positivity)))
  exact le_of_eq (by unfold coefficient; push_cast; ring)

theorem numeric (big : 2 ≤ n) (lp : 0 < L) (sm : ε < margin C)
    (setup : PrimeCuts.Uniform K C c L n ε)
    (cap : t ≤ 2^(exponent L c (costLog n) (tableZ n ε))) :
    (t:ℝ) ≤ 2^(coefficient L c*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  have e := Nat.cast_le (α := ℝ) |>.mpr cap
  rw [Nat.cast_pow,←Real.rpow_natCast,Nat.cast_ofNat] at e
  exact e.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (real_bound big lp sm setup))

end QIso.PositionScan

