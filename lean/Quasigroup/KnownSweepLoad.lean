import Quasigroup.KnownSweepComplete
import Quasigroup.FollowUpdate

/-! Load each certified sheet, including an empty one. A redundant name requires at most a single comparison of point colors, without running any product expansion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownSweep
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Sweep KnownBoard Glue
variable {X Y : Type u} {s : State (Perm α)} {r : Perm α} {L : List (Perm α)}
open Grow Geometry Follow
variable [Fintype α] (law : Laws.{u} c) (w : Room n c ε)
    (count : Fintype.card α ≤ n) (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    {A B : Set α} {P Q : Table α} {H : Stage P} {K : Stage Q} {a : Ink α}
set_option maxHeartbeats 3200000
open Finset
variable {H' : Stage P} {K' : Stage Q}
    (o : Sheet H K) (cert : PointCode.Record o l (Follow.price n (tableZ n ε)))
    (K' : Stage Q) (a : Ink α)

def load : PointCode.Packet (Run.fromSheet o) l n c ε :=
  PointCode.load law count room o cert

def renew : Recorded α l n c ε (State (Perm α)) :=
  if K.S = K'.S then
    let d := Pass.start (Run.fromSheet o) (load law count room o cert)
    let e := d.filterPoints law w count room a
    ⟨e.current.map.write (S := H.S) (T := K.S),e.book⟩
  else ⟨none,Book.empty⟩

theorem renew_iff (f : Perm α) :
    Has (renew law w count room o cert K' a).value f ↔ Has (Problem.renew o K' a) f := by
  unfold renew Problem.renew
  split
  · dsimp only [Problem.repaint]
    rw [Motion.write_iff,Motion.write_iff]
    exact and_congr_left fun _ => (Pass.filter_reads law w count room _ a f).trans
      ((Run.fromSheet o).reads_tint Run.member Run.member_ok a f).symm
  exact Iff.rfl

theorem renew_count :
    (renew law w count room o cert K' a).book.tries = 0 ∧
      (renew law w count room o cert K' a).book.calls.length ≤ 1 := by
  unfold renew
  split
  · exact ⟨rfl,le_rfl⟩
  exact ⟨rfl,Nat.zero_le _⟩

end QIso.KnownSweep

