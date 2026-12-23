import Quasigroup.ShearPlanModel
import Quasigroup.PositionScanInstance

/-! Install the grouped procedure on the right action of each actual branch. No independent terminal solver input is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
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

def board (L₀ : TableFor Z b) (W : Board Z.cut.J)
    (fix : W.Fixed (VectorChain.kernel Z b))
    (q : Charts Z.cut.data.view.range h (L*d) a) (limit : W.degree ≤ h) :
    PositionScan.Supply L₀ W fix q limit := by
  letI := L₀.property.right fix
  exact model q.axes q.price R facts P cap large (PositionScan.model L₀ W fix q limit) ℕ

def data (i : Instance c d z L B H Z U T) : i.Data := fun g =>
  let F := branchAt i.deg i.base (by positivity) i.ac.toReady T g
  board R facts i.params cap large (build i.deg i.base i.ac) F.route.last F.route.fixed
    i.chart ((VectorChain.size i.deg i.base (by positivity) i.ac.toReady T g).trans i.limit)

end QIso.ShearPlan

