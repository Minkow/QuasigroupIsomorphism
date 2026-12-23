import Quasigroup.KnownBoardAllocation
import Quasigroup.FollowExpense

/-! Every recorded input in a complete guide, including all intermediate root insertions, inherits the two simultaneous bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Sweep Geometry Follow Agenda Finset
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
    {s : Stack.Scale} {I : Type v} {A : Finset H.Orbits} {B : Finset K.Orbits} {a : Ink α}
variable (law : Laws.{u} c) (w : Window n c ε)
    (d : Guide H K A B a I) (o : Sheet H K) (r : List I)
    (b : Setup α n (tableZ n ε) s)
    (cert : Certified o l (((tableZ n ε ^ 6:ℕ):ℝ)*Real.logb 2 n))
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
include law w b cert room
theorem interim : ∀ request ∈ (Names.measured o (Guide.paint o A B a) d.src d.dst r).log,
    Allocation l n c ε request.input := by
  induction r with
  | nil =>
    exact KnownBoard.inspect law w cert room (Agenda.level_bound H b.upper |>.trans_eq b.d_eq) (Names.portion K d.dst [])
      (Guide.paint o A B a)
  | cons i r ih =>
    intro request e
    rw [Names.measured] at e
    dsimp only [Trace.next,Problem.charged,Problem.issue] at e
    rcases List.mem_append.mp e with v|v
    · exact ih _ v
    exact KnownBoard.billed law w (d.previous o r b cert) room (Agenda.level_bound (Names.portion H d.src r) b.upper |>.trans_eq b.d_eq)
      (Names.point H d.src i) (H' := Names.portion H d.src (i::r))
      (Names.inserting H d.src r i (Names.point_in H d.src i))
      (Names.portion K d.dst (i::r)) (Guide.paint o A B a) request v

theorem groups : ∀ request ∈ (d.measured o).log,
    Allocation l n c ε request.input := by
  intro request e
  unfold Guide.measured Names.evaluate at e
  dsimp only [Trace.next,Problem.repeated,Problem.issue] at e
  rcases List.mem_append.mp e with v|v
  · exact interim law w d o d.list b cert room request v
  exact KnownBoard.inspect law w (d.previous o d.list b cert) room (Agenda.level_bound (Names.portion H d.src d.list) b.upper |>.trans_eq b.d_eq)
    (expand K B) (Guide.paint o A B a) request v


end QIso.KnownBoard

