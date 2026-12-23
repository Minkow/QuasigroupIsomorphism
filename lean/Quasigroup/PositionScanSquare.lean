import Quasigroup.PositionScanUnits

/-! Bound the final degree exponent directly from the slot inequality. This avoids applying a fixed-rank asymptotic formula at a growing rank. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open PrimeCuts Clifford
universe u
variable {d z L B c W x t h n : ℕ}
set_option maxHeartbeats 830000

variable (P : Parameters c d z L B) (win : Space d z L B W)
include P

theorem positive : 0 < L*d := Nat.mul_pos P.size (P.size.trans_le P.small)

theorem small_mass : B*d^2 ≤ 2^units (L*d) := by
  have e : costLog (B*d^2) ≤ d :=
    (show costLog (B*d^2) ≤ 16*costLog (B*d^2)+43 by omega).trans
      ((Nat.le_mul_of_pos_right _ P.positive).trans P.rank)
  have b : d ≤ L*d := Nat.le_mul_of_pos_left d P.size
  exact Nat.lt_log2_self.le.trans
    (Nat.pow_le_pow_right (by decide) (e.trans (b.trans (linear (positive P)))))

include win in
theorem height_control : height L B W d z ≤ units (L*d) := by
  have a := win.slots
  unfold PrimeCuts.arity at a
  have m : slope L B W z ≤ FlagRun.size (L*d) := by omega
  have u : 4*height L B W d z ≤ 2*units (L*d) := by
    calc
      _ ≤ 4*height L B W d z * z := Nat.le_mul_of_pos_right _ P.positive
      _ = slope L B W z * d := by unfold PrimeCuts.height PrimeCuts.slope;ring
      _ ≤ FlagRun.size (L*d)*(L*d) := Nat.mul_le_mul m (Nat.le_mul_of_pos_left d P.size)
      _ ≤ _ := small_product (positive P)
  omega

end QIso.PositionScan

