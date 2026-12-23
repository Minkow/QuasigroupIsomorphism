import Quasigroup.RebuiltVertex

/-! The selected children and the full activity record are obtained from the same batch. No cardinality assumption is imposed on a failed proposal. -/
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
variable (law : Laws.{u} c) (w : FibreScale.Ready n c ε)
    (b : Agenda.Setup α n (tableZ n ε) s)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
open Stack
variable (t : Terminal P Q)
variable (h : C.Proper s) (e : Event n (tableZ n ε) C D k) (r : Route n (tableZ n ε) D)
    (V : View C Q) (f : Follow.Fits s C.stage.level l)
    (cert : PointCode.Record V.sheet l (Follow.price n (tableZ n ε)))

include b h f in
theorem room_of : Carry.volume l ≤ 2*Real.logb 2 n := by
  rw [← b.d_eq]
  exact (f.total h.bounded).1

include b h f in
theorem next_room : Carry.volume (nextAxes e l) ≤ 2*Real.logb 2 n :=
  room_of b ((e.paid b h).step.proper h) (f.step b h e)

def next : Instruction (Vertex P Q s n c ε) (Answer α) × Report α s n c ε :=
  let a := room_of b h f
  let B := request law w b a e V cert (next_room b h e f)
  (branch ((e.paid b h).step.proper h) r (f.step b h e)
      (B.release k) (branch_paid law w b a e V cert (next_room b h e f)),
    B.report b (price_bound law w b a e V cert (next_room b h e f)) f h.bounded)

theorem next_exact (g : Perm α) : g ∈ V.live ↔
    (next law w b h e r V f cert).1.means represents accepts g := by
  dsimp only [next]
  rw [branch_ok]
  exact branch_cover law w b (room_of b h f) e V cert (next_room b h e f) g

theorem limited :
    Stack.Local s (children law w b (room_of b h f) e V cert (next_room b h e f)).length
      (some (C.state h)) (some (D.state ((e.paid b h).step.proper h))) :=
  (e.paid b h).step.legal h (logCount_mono
    (branch_count law w b (room_of b h f) e V cert (next_room b h e f)))

end QIso.Rebuilt

