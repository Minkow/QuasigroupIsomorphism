import Quasigroup.AxisPlanReceipt
import Quasigroup.ResidualScanPrice

/-! The width requirement holds for the same choice of exponent as the outer table algorithm. Its threshold is uniform over group-order coefficients in the prescribed envelope. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisPlan
open PrimeCuts Filter Clifford
universe u v
variable {K C : ℕ} {ε : ℝ}
set_option maxHeartbeats 1200000

def Fits (K C n : ℕ) (ε : ℝ) :=
  ∀ B : ℕ, 0 < B → B ≤ envelope K C (tableZ n ε) (costLog n) →
    256*(allowance B (tableZ n ε) + 1)^3 < B*costLog n^2

theorem eventually_fits (K C : ℕ) (ep : 0 < ε) (sm : ε < margin C) :
    ∀ᶠ n : ℕ in atTop, Fits K C n ε := by
  filter_upwards [dominates K C ep sm,dimensions_tend.eventually windows,eventually_ge_atTop 1]
    with n h w big
  have z : tableZ n ε ≤ capAt (costLog n) :=
    (integer_scale big ep).trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ costLog n from Nat.succ_pos _)) (sm.le.trans (narrow C))))
  exact fun _ b a => SliceLift.enough w (a.trans h) z b

end QIso.AxisPlan

