import Quasigroup.CallCostWidth
import Quasigroup.AxisStepsPrice
import Quasigroup.PositionScanTariff

/-! Bound the polynomial in the actual number of points and field digits. Neither the point set nor the whole permutation module has logarithmic size in general. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Mixed AxisSteps PositionScan
variable {t N k m n : ℕ}
set_option maxHeartbeats 1430000

theorem slots_le (size : N ≤ 2^t) : slots N (2^t) ≤ 2^(2*t) := by
  have h : (2^t).log2 ≤ t :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.log2_self_le (by positivity))
  rw [slots,two_mul,pow_add]
  exact Nat.mul_le_mul size ((Nat.add_le_add_right h 1).trans Nat.lt_two_pow_self)

theorem poly (pos : 0 < t) (size : N ≤ 2^t) (bound : k ≤ 2^(2*t)) :
    budget N k ≤ 2^(84*t) := by
  have u : k+1 ≤ 2^(3*t) :=
    PositionScan.pair (k := 2) pos bound (Nat.pow_pos (by decide))
  have j : maxImage N k ≤ 2^(61*t) := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul u u) 10) size).trans
    rw [←pow_add,←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have z : 1 + maxImage N k ≤ 2^(62*t) :=
    PositionScan.pair (k := 61) pos (Nat.pow_pos (by decide)) j
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left bound 11) z).trans
  rw [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem one_run (pos : 0 < t) (size : N ≤ 2^t)
    (index : n ≤ 2^(28*t)) (bound : k ≤ slots N (2^t)) :
    n * budget N k ≤ 2^(112*t) := by
  apply (Nat.mul_le_mul index (poly pos size (bound.trans (slots_le size)))).trans
  rw [←pow_add,←Nat.add_mul]

end QIso.CallCost

