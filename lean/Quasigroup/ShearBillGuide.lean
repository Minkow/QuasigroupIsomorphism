import Quasigroup.ShearPlanPolicy
import Quasigroup.LayerBillDocket

/-! Replay the hard case and every restricted digit on the grouped axes. Both the degree and the coefficient cutoff are at most the original tuple bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearBill
open Carry Wiring PrimeCuts
universe u v w z
variable {I : Type u} (A : I → Axis.{u}) [Fintype I]
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 1600000
open FlagRun PositionScan
variable {d z L B H c a : ℕ} (b : ExplicitPosition.Budget A a (L*d))
open Tensor.Problem FlagScan
variable (R : SmallMove.Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (P : Parameters c d z L B) (cap : L^2 ≤ B)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 295000
set_option synthInstance.maxSize 16700
open DigitTrace CallCost ShearPlan
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 370000

def guide :
    HardGuide (inputs A) (d := d) (z := z) (L := L) (m := 2^(L*d)) (B := B)
      (N := 2^units (L*d)) (ShearPlan.hard A b facts P large) (2^(112*units (L*d))) := by
  let n := AxisPlan.capacity d L 1
  have pos : 0 < n := by unfold n AxisPlan.capacity; omega
  have room : 4*(L*d) ≤ n := by unfold n AxisPlan.capacity; omega
  have w := linear (positive P)
  have x := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 28 w)
  intro K _ _ f inj
  exact byProgram (inputs A) P large (MatrixMeet.first_ok A)
    (b.total.trans (Nat.pow_le_pow_right (by decide) (by unfold n AxisPlan.capacity; omega)))
    ((volume_eq A).le.trans b.total) facts (AxisPlan.supply (inputs A) P large pos room)
    ((positive P).trans_le w) le_rfl (Nat.pow_le_pow_right (by decide) w) x f inj

def per (J : Subgroup (Changes A)) :
    PolicyGuide (ShearPlan.policy A b R facts P cap large J) (ratePerDigit d z L) := by
  letI := Wiring.finite A
  have w := linear (positive P)
  exact policyGuide (inputs A) (rows A) (keys A) R facts.primitive
    ((volume_eq A).le.trans b.total) P (separated A) (soluble A) (ShearPlan.order A b cap)
    (MatrixMeet.first A) (MatrixMeet.first_ok A) b.total J (ShearPlan.hard A b facts P large)
    ((positive P).trans_le w) le_rfl (Nat.pow_le_pow_right (by decide) w)
    (guide A b facts P large)

end QIso.ShearBill

