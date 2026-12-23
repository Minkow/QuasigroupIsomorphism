import Quasigroup.ShearBillStack
import Quasigroup.ShearBillCall
import Quasigroup.ShearPlanSlots
import Quasigroup.ShearBillPrices

/-! Every completed flag instruction uses its own final board. Normalizations and new splits have no shear digits. Assemble the charges over the very same flag tree. -/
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

variable {X : Type u} [MulAction (Changes A) X] [Fintype X] {Z : Type v}
    {f g : X → Z} {s : View A}

def available (x : ℕ) := 2 * FlagRun.size x ^ 2

include b in
omit [MulAction (Changes A) X] [Fintype X] in
theorem limit (q : Call s f g (bounds A (L*d))) :
    count s (bounds A (L*d)) ≤ available (L*d) :=
  (schedule A b s).property.symm.le.trans (slots A b s q.normal)

def instruction (t : FlagRun.Task s f g (bounds A (L*d))) :
    Docket (prices d z L) (available (L*d)) 1 :=
  match t with
  | .normalize .. | .again .. => Docket.empty _ _ _
  | .done q v =>
    let k := kit A b R facts P cap large
    let fee : ∀ w : View A, PricedPolicy (k.policy w) (prices d z L) :=
      fun w => priced A b R facts P cap large win w.flags.stabilizer
    Docket.ofTrace (terminal k fee q v) (limit A b q)

def tree (F : FlagRun.Plan A f g (bounds A (L*d))) (s : View A) :
    let k := kit A b R facts P cap large
    Docket (prices d z L) (available (L*d)) (F.tree (k.supply F) s).nodes :=
  traverse (F.script ((kit A b R facts P cap large).supply F))
    (fun w => instruction A b R facts P cap large win (F w)) _ s

end QIso.ShearBill

