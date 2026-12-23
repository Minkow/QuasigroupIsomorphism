import Quasigroup.AxisReturnAnswer

/-! Use the same measured marked solver after every successful root comparison. The program returns the whole residual coset before lifting back to the layer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 370000

variable (M : C.Ready) (ne : prime C.K ≠ 0)

variable {β δ : Type u} {F : Call V 3 (fun _ => (k:ℝ)*m) O}
    {Q : Table β} {w : Follow.Ink δ} {u : α → δ} {v : β → δ} {e : α ≃ β}
    (U : Origin F Q w u v e n k) (q : FibreArchive.Path F C n k)

def run (U : Origin F Q w u v e n k) (q : FibreArchive.Path F C n k)
    (ne : prime C.K ≠ 0) : FibreGrid.Reply (C.additive M f).points
    (price (FibreLink.profile p.w.toReady k) (rate n c ε)) := by
  let Z := FibreSlot.slots U q f
  exact project p size room t A f Z M ne (AxisReturn.finish p size room t A f Z M ne)

end QIso.FibreWindow

