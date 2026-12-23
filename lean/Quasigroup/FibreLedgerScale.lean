import Quasigroup.FibreLedgerPowers
import Quasigroup.FibreLedgerBounds

/-! One node has one lifting table and at most one new orbit table. Use the same scale for both and for the node count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLedger
open Clifford FibrePrice FibreAction
universe u
variable {n k c R M d b w q : ℕ} {ε : ℝ}
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 18000
variable (big : 2 ≤ n)
include big

theorem per_node (k : ℕ) :
    allowance n k (maximum n k) (FibreEntry.exponent n) ≤ (scale n k)^57 := by
  let S := scale n k
  obtain ⟨(r : 6 ≤ S),x,_,_⟩ := basics big k
  have z : n^k ≤ S := le_max_right _ _
  have y : n*n^k ≤ S^2 :=
    (Nat.mul_le_mul (by omega : n ≤ S) z).trans_eq (by ring)
  have a := width big k
  have b : 2*maximum n k ≤ S^6 := (Nat.mul_le_mul_left _ a).trans (absorb (by omega : 2 ≤ S))
  have c := sift r b ((Nat.mul_le_mul b b).trans_eq (by ring)) (size big k)
  have d : maximum n k * (maximum n k * tourFee (maximum n k) (n*n^k)) ≤ S^56 :=
    (orbit r a y).trans (Nat.pow_le_pow_right (by omega) (by decide))
  refine (Nat.add_le_add c d).trans ?_
  rw [←two_mul]
  exact absorb (by omega : 2 ≤ S)

theorem whole (k : ℕ) :
    (2+6*(costLog n*k*n))*allowance n k (maximum n k) (FibreEntry.exponent n) ≤
      (scale n k)^66 := by
  have nodes : 2+6*(costLog n*k*n) ≤ (scale n k)^9 := (Nat.le_mul_of_pos_right _
    (show 0 < FibreEntry.exponent n+2 by omega)).trans (number big k)
  exact (Nat.mul_le_mul nodes (per_node big k)).trans_eq (by ring)
end QIso.FibreLedger

