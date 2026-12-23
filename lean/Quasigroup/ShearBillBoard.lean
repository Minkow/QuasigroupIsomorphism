import Quasigroup.ShearBillMask
import Quasigroup.ShearBillBatch
import Quasigroup.ShearPlanData

/-! Lift the mask log to a terminal comparison using its computed image, section table, and actual orbit traversal. -/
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

variable {n r p m : ℕ} (ac : Access Z b r p n) (table : TableFor Z b)
    (W : Board Z.cut.J) (fix : W.Fixed (VectorChain.kernel Z b))
    (O : Deck W.X) (q : Charts Z.cut.data.view.range h (L*d) a) (limit : W.degree ≤ h)

def comparison (U : List Y) (m : ℕ) :
    Docket (prices d z L) (available (L*d)) (PositionScan.compute ac table W fix O q limit
      (ShearPlan.board R facts P cap large table W fix q limit) U m).2 := by
  letI := O.dec
  letI := table.property.left fix
  letI := table.property.right fix
  let v := ShearPlan.board R facts P cap large table W fix q limit
  let M := PositionScan.model table W fix q limit
  let m₀ := methods table W fix q limit U m v
  let p₀ := priceTable table W fix q limit v U m
  let d₀ := table.property.data fix O (Isolation.all_keys ac.split.2.2.1)
  let x := measured d₀ m₀ p₀ W.source W.target (mask q.axes q.price R facts P cap large win M)
    (Sims.member U m) 1 (Isolation.asKeys ac.split.2.2.1) O.entries
  exact x.reserve (Nat.le_add_left _ _)

end QIso.ShearBill

