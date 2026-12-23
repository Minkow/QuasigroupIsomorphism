import Quasigroup.RebuiltBatch
import Quasigroup.RebuiltNamed

/-! Replace the solver for singleton and short tuple events. The list order and the number of proposed children are unchanged. -/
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
variable (V : View (pos H (p::L)) Q) (cert : PointCode.Record V.sheet l (Follow.price n (tableZ n ε)))

def single (i : H.Orbits) : Batch (enlarged H (p::L) {i}) Q l n c ε :=
  ⟨0,V.top.toList.map fun j => named law w b room V cert (V.oneGuide i j)⟩

theorem single_fits (i : H.Orbits) :
    (single law w b room V cert i).Fits (Tally.single V i) :=
  ⟨rfl,along V.top.toList _ _ (fun j =>
    named_fits law w b room V cert (V.oneGuide i j) b.positive)⟩

variable (T : Finset (H.scope p.mark).Orbits)

def rapid : Batch (enlarged H (p::L) (p.lift T)) Q l n c ε :=
  ⟨0,univ.toList.map fun j => named law w b room V cert (V.tupleGuide T j)⟩

theorem rapid_fits (h : (H.scope p.mark).Rapid (tableZ n ε) T) :
    (rapid law w b room V cert T).Fits (Tally.rapid V T) := by
  refine ⟨rfl,along univ.toList _ _ (fun j =>
    named_fits law w b room V cert (V.tupleGuide T j) ?_)⟩
  change (univ : Finset ↥T).toList.length ≤ n
  rw [length_toList,card_univ,Fintype.card_coe]
  exact h.2.2.1.trans b.ready.lowerN

end QIso.Rebuilt

