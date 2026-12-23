import Quasigroup.TerminalScanBaseline
import Quasigroup.QuotientScanData

/-! Build a reusable right inverse on the actual image, using only the two point lists and generators for the derived term. -/
set_option autoImplicit false
namespace QIso.TerminalScan
open Short Shifts VectorModel Separation
universe u v w
variable {G C : Type u} [Group G] [Group C] {D : Subgroup G} [D.Normal]
    {π : G →* C} {back : C → G} {T : List G} {B : Board G}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000

open Subgroup QuotientScan
variable (E : Data G) {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y]
    {n k : ℕ} {V : List Y} (sx : Nat.card E.X ≤ n) (sy : Nat.card Y ≤ k)
    (bg : Sims.Base (⊤ : Subgroup G) V)
set_option synthInstance.maxSize 8192

theorem rangeBase : Sims.Base (⊤ : Subgroup E.view.range) E.points :=
  fun x _ h => Subtype.ext (E.base x.val (mem_top _) h)

omit [D.Normal] in
def prepare (gen : groupOf T = D) (full : D.map E.view.rangeRestrict = ⊤) :
    {L : Sims.Lifter G E.view.range // Section D E.view.rangeRestrict L.back} := by
  letI := E.dec
  exact ⟨Sims.lifter E.view.rangeRestrict E.points V (n+k) T,
    by_table (Sims.lifter_exact E.view.rangeRestrict E.points V (Nat.add_le_add sx sy)
      (rangeBase E) bg T) gen full⟩

end QIso.TerminalScan

