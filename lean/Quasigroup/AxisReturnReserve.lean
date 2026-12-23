import Quasigroup.AxisReturnFuel

/-! Split the existing fee into two equal upper bounds. The enlarged-order preparation fits in the first and the original-order traversal and call ledger fit in the second. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisReturn
open Clifford PrimeCuts AxisScale
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 18200
set_option synthInstance.maxHeartbeats 307000

variable (w : FibreScale.Ready n c ε)
include w

open KnownBoard

def reserve (n c : ℕ) (ε : ℝ) :=
  (2:ℝ)^((ShearBill.coefficient 2 c - 1) * KnownBoard.exponent n ε)

omit w in
theorem ample (c : ℕ) : 501 ≤ ShearBill.coefficient 2 c := by
  unfold ShearBill.coefficient PositionScan.extra PositionScan.coefficient
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) (Factors.Common.exponent c)]

theorem sum : reserve n c ε + reserve n c ε ≤ KnownBoard.fee n c ε := by
  rw [←two_mul]
  refine (mul_le_mul_of_nonneg_right (FibreScale.two w) (by unfold reserve; positivity)).trans ?_
  unfold reserve FibreScale.base KnownBoard.fee
  rw [←Real.rpow_add (by norm_num)]
  exact le_of_eq (by congr 1; ring)

theorem spare : FibreScale.base n ε ^ 500 ≤ reserve n c ε := by
  unfold reserve FibreScale.base
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith [ample c])
    (by linarith [exponent_ge w.core.toWindow])

theorem pre :
    KnownBoard.cost (FibreScale.enlarge n ε) c (FibreScale.tune ε) ≤ reserve n c ε := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold KnownBoard.coefficient
  have h := ample c
  have y := exponent_ge w.lifted.core.toWindow
  exact le_trans (b := (ShearBill.coefficient 2 c - 1) *
    (2*KnownBoard.exponent (FibreScale.enlarge n ε) (FibreScale.tune ε)))
    (by nlinarith) (mul_le_mul_of_nonneg_left (FibreScale.twice w) (by linarith))

end QIso.AxisReturn

