import Quasigroup.FibrePinProject
import Quasigroup.FibreGateAnswer
import Quasigroup.FibreScaleEntry

/-! Both projection procedures now use the original rows on the actual image group. Nonabelian leaves use the full marked calculation and charge all projected searches. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open FibreArchive FibreAction FibreScale FibreMeter KnownBoard PrimeCuts Carry
variable [Finite O]
open Clifford FibreLink FibrePass
variable {Q : Table β} {w : Follow.Ink δ} {i : α → δ} {j : β → δ} {e : α ≃ β}
    {m : ℕ} {D C : Call V 3 (fun _ => (k:ℝ)*m) O} (U : Origin D Q w i j e n k)
namespace Provider
variable (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) {T : Type u} (t : Input C T n k)
    (A : Frame C (maximum n k)) (q : FibreArchive.Path D C n k)

def service :
    FibreDrive.Service D T n k (maximum n k) where
  l := profile p.w.toReady k
  rate := rate n c ε
  ask {C} t A q mode := by
    cases mode with
    | base => exact p.base U size room t A q
    | unary => exact FibrePin.unary U p size room t A q
  last t A q a h last := FibreGate.terminal U p size room t A q a h last

end Provider

end QIso.FibreRead

