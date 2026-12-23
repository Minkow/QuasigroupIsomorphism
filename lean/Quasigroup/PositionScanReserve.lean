import Quasigroup.PositionScanAudit
import Quasigroup.PositionScanExpansion
import Quasigroup.PositionScanPriced

/-! A budget for any subgroup policy implemented by one restriction per digit at the stated relative index cap. -/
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

include size law in
theorem reserve :
    let o := i.inspect data pol
    (reply o.answer).Correct T.board.Match ∧
    (o.answer = none ↔ ¬∃ g, T.board.Match g) ∧
    (∀ g M, o.answer = some (g,M) → M.length ≤ B*d^2) ∧
    o.allowance (2^(2*L*d^2/z)) ≤ 2^(exponent L c d z + 2*L*d^2/z + 1) := by
  have e := i.capped data pol size law
  exact ⟨e.1,rejected_iff e.1,e.2.1,Receipt.expansion _ _ _ e.2.2⟩

end Instance

end QIso.PositionScan

