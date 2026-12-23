import Quasigroup.PositionScanInstance

/-! A parametric estimate for any valid choices of the two internal solvers. This counts designated operations and makes no bit-time claim about those solvers. -/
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

namespace Instance
variable (i : Instance c d z L B H Z U T)
    (data : i.Data) (pol : Prime Z d z L B H T) (size : Factors.PrimitiveSize.{u})
    (law : PrimitiveInput.{u} c)

include size law in
theorem estimate :
    let o := i.run data pol
    (Schreier.reply o.1).Correct T.board.Match ∧
    (∀ g M, o.1 = some (g,M) → M.length ≤ B*d^2) ∧
    o.2 ≤ 2^(exponent L c d z) := by
  have a := summary i.deg i.base (by positivity) i.ac T i.chart i.limit data i.mass pol size law
  exact ⟨a.1,a.2.1,a.2.2.trans (num i.params i.win)⟩

def reference :=
  i.run i.defaultData (direct (H := H) (d := d) i.deg i.base Z z L B T)

include size law in
theorem reference_ok :
    let o := i.reference
    (Schreier.reply o.1).Correct T.board.Match ∧
    (∀ g M, o.1 = some (g,M) → M.length ≤ B*d^2) ∧
    o.2 ≤ 2^(exponent L c d z) :=
  i.estimate i.defaultData (direct (H := H) (d := d) i.deg i.base Z z L B T) size law

end Instance

end QIso.PositionScan

