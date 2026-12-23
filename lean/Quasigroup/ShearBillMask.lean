import Quasigroup.ShearBillTree
import Quasigroup.ShearPlanModel
import Quasigroup.PositionScanCharge

/-! Register the digit log on a single masked comparison. Keep the enclosing request and separate pair-intersection counter in the original terminal account. -/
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
variable (win : Space d z L B (scale L H))

open ExplicitPosition
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
variable {C : Type u} [Group C] {X : Type u} [MulAction C X] (M : Model C X A a)

def mask (S : List C) (f g : X → Option ℕ) :
    Docket (prices d z L) (available (L*d))
      (record M b (ShearPlan.model A b R facts P cap large M ℕ) S f g).2 := by
  let F := M.build 1 S f g b
  let k := kit A b R facts P cap large
  let s := FlagRun.start A
  let n := (F.tree (k.supply F) s).nodes
  refine (tree A b R facts P cap large win F s).reserve ?_
  exact (Nat.le_add_right n _).trans (Nat.le_add_left _ _)

end QIso.ShearBill

