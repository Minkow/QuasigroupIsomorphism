import Quasigroup.FibreLedgerEntry
import Quasigroup.FibrePriceReserve

/-! Reconstruction scans and the newly metered table work fit together inside the earlier budget. This uses a lower bound on the existing coefficient, with no change of parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLedger
open Clifford FibrePrice FibreAction
universe u
variable {n k c R M d b w q : ℕ} {ε : ℝ}
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 18000
theorem combined (big : 2 ≤ n) (k : ℕ) :
    count n k * per n k + (scale n k)^66 ≤ (scale n k)^67 := by
  have h := (basics big k).1
  have y : count n k * per n k ≤ (scale n k)^21 :=
    (Nat.mul_le_mul (number big k) (one big k)).trans_eq (by ring)
  have q := y.trans (Nat.pow_le_pow_right (by omega : 0 < scale n k) (by decide : 21 ≤ 66))
  exact (Nat.add_le_add_right q _).trans ((two_mul _).symm.trans_le
    (absorb (by omega : 2 ≤ scale n k)))

theorem coefficient (c : ℕ) : (67:ℝ) ≤ ShearBill.coefficient 2 (BatchFee.step c) + 17 := by
  have h : 0 ≤ PositionScan.extra 2 (BatchFee.step c) := by
    unfold PositionScan.extra PositionScan.coefficient
    positivity
  unfold ShearBill.coefficient
  norm_num
  linarith

theorem reserve (u : NameBoard.Ready n c ε) (top : k ≤ PrimeCuts.tableZ n ε ^ 6)
    {v l : ℕ} (scans : v ≤ count n k) (bill : l ≤ (scale n k)^66) :
    ((v*per n k+l:ℕ):ℝ) ≤ NameBoard.budget n (BatchFee.step c) ε := by
  have h := (Nat.add_le_add (Nat.mul_le_mul_right (per n k) scans) bill).trans
    (combined u.core.big k)
  have s := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_pow] at s
  refine s.trans ((pow_le_pow_left₀ (by positivity) (factor u top) 67).trans ?_)
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num; exact coefficient c)
    (by linarith [KnownBoard.exponent_ge u.core.toWindow])
end QIso.FibreLedger

