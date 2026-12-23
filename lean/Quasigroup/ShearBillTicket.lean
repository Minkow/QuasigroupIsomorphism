import Quasigroup.ShearBillBoard
import Quasigroup.DigitTraceRows

/-! Measure every terminal comparison on an actual representative. A diagonal rejection can still have incurred work inside its flag search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearBill
open Carry Wiring Tensor.Problem FlagScan PrimeCuts
open TerminalScan Shifts Short VectorModel Separation VectorChain PositionScan
universe u v
variable {G : Type u} [Group G] [Finite G] {Z : KernelScan.Output G}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y}
    {c d z L B H h a b : ℕ} {T : Stage G}
    (R : SmallMove.Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (P : Parameters c d z L B) (cap : L^2 ≤ B)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 295000
set_option synthInstance.maxSize 16700
open ShearPlan
variable (win : Space d z L B (scale L H))
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 365000

variable (i : Instance c d z L B H Z U T)
    (pol : Instance.Prime Z d z L B H T)

def item (g : G) :
    Docket (prices d z L) (available (L*d))
      (input i.deg i.base (by positivity) i.ac T i.chart i.limit (data R facts cap large i) g).2 := by
  let F := branchAt i.deg i.base (by positivity) i.ac.toReady T g
  exact comparison R facts i.params cap large i.win i.ac (build i.deg i.base i.ac)
    F.route.last F.route.fixed F.order i.chart
    ((VectorChain.size i.deg i.base (by positivity) i.ac.toReady T g).trans i.limit) U _

def digits : ℕ := (Z.cut.lists.1.map fun g => (item R facts cap large i g).used).sum

theorem digit_limit :
    digits R facts cap large i ≤
      available (L*d) * (i.inspect (data R facts cap large i) pol).terminal := by
  let u := fun g => item R facts cap large i g
  let v := ticket i.deg i.base (by positivity) i.ac T i.chart i.limit
    (data R facts cap large i) i.mass pol
  change (Z.cut.lists.1.map fun g => (u g).used).sum ≤
    available (L*d) * ((Z.cut.lists.1.map v).map Receipt.terminal).sum
  induction Z.cut.lists.1 with
  | nil => simp
  | cons g xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (u g).bound ih

end QIso.ShearBill

