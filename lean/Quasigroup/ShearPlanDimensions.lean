import Quasigroup.ShearPlanReserve
import Quasigroup.ShearPlanInputs
import Quasigroup.ExplicitPositionBudget

/-! Distinguish the order of the full linear group, the degree of its base action, and the number of digits in the shear series. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
open Carry Wiring PrimeCuts
universe u v w z
variable {I : Type u} (A : I → Axis.{u}) [Fintype I]
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 1600000
open FlagRun PositionScan
variable {d z L B H c a : ℕ} (b : ExplicitPosition.Budget A a (L*d))

include b in
theorem order (cap : L^2 ≤ B) : Nat.card (Changes A) ≤ 2^(B*d^2) := by
  refine (Copies.group_size A b.total).trans (Nat.pow_le_pow_right (by decide) ?_)
  calc
    _ = L^2*d^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ cap

include b in
theorem small (cap : L^2 ≤ B) (s : View A) :
    Nat.card s.flags.stabilizer ≤ 2^(B*d^2) := by
  letI := Wiring.finite A
  exact (Nat.card_le_card_of_injective _ s.flags.stabilizer.subtype_injective).trans (order A b cap)

include b in
theorem field : modulus A ≤ 2^(L*d) :=
  (modulus_bound A b.primes).trans (Nat.pow_le_pow_right (by decide) (width b.room))

include b in
theorem base_short : (MatrixMeet.first A).length ≤ 2*(L*d) :=
  MatrixMeet.first_short A b.total

end QIso.ShearPlan

