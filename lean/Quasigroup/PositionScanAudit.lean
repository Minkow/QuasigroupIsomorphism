import Quasigroup.PositionScanAccount
import Quasigroup.PositionScanEstimate

/-! Expose the two totals on the actual comparison. Only the returned digit count is expanded when budgeting inner subproblems. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open TerminalScan VectorChain VectorModel Short Shifts PrimeCuts
universe u v
variable {G : Type u} [Group G] [Finite G]
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y]
    {c d z L B H : ℕ} {Z : KernelScan.Output G} {U : List Y} {T : Stage G}
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

open Clifford Schreier Glue
namespace Instance
variable (i : Instance c d z L B H Z U T)
    (data : i.Data) (pol : Prime Z d z L B H T) (size : Factors.PrimitiveSize.{u})
    (law : PrimitiveInput.{u} c)

def inspect := details i.deg i.base (by positivity) i.ac T i.chart i.limit data i.mass pol

theorem erased : (i.inspect data pol).pair = i.run data pol :=
  collapse i.deg i.base (by positivity) i.ac T i.chart i.limit data i.mass pol

include size law in
theorem separate :
    let o := i.inspect data pol
    o.terminal ≤ Z.cut.lists.1.length *
      tariff (L*d) c (2^(height L B (scale L H) d z)) ∧
    o.digits ≤ Z.cut.lists.1.length * Nat.log 2 (Nat.card (VectorChain.kernel Z (B*d^2))) :=
  account i.deg i.base (by positivity) i.ac T i.chart i.limit data i.mass pol size law

include size law in
theorem capped :
    let o := i.inspect data pol
    (reply o.answer).Correct T.board.Match ∧
    (∀ g M, o.answer = some (g,M) → M.length ≤ B*d^2) ∧
    o.terminal+o.digits ≤ 2^(exponent L c d z) := by
  have e := i.estimate data pol size law
  rw [←i.erased data pol] at e
  exact e

end Instance

end QIso.PositionScan

