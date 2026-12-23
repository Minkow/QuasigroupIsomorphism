import Quasigroup.RebuiltReport
import Quasigroup.RebuiltSeed

/-! Record every root guess, with a separate exact solution of its generated subtable. Empty answers are charged identically. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Equiv Finset Follow Agenda Geometry Carry KnownBoard KnownSweep PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17400
set_option synthInstance.maxHeartbeats 310000
variable (law : Laws.{u} c) (w : Room n c ε)
    (b : Agenda.Setup α n (tableZ n ε) s)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)

variable (P Q : Table α) (x : α)

def initialBatch : Batch (Agenda.initial P x) Q [] n c ε :=
  ⟨0,(List.finRange (Fintype.card α)).map fun i =>
    root law w b P Q x ((Fintype.equivFin α).symm i)⟩

theorem initial_fits :
    (initialBatch law w b P Q x).Fits (Tally.firstBatch P Q x) :=
  ⟨rfl,along (List.finRange (Fintype.card α)) _ _
    (fun i => root_fits law w b P Q x ((Fintype.equivFin α).symm i))⟩

def opening : Report α s n c ε :=
  (initialBatch law w b P Q x).report b
    ((initial_fits law w b P Q x).bounded (Tally.first_good P Q x b))
    (Follow.Fits.empty.{u} s (le_refl (0 : ℝ))) s.dpos.le

end QIso.Rebuilt

