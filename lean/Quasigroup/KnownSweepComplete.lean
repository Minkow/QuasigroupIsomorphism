import Quasigroup.KnownSweepBuild

/-! Reject a mismatch of the generated carriers before running the point solver. A successful size check pays for all product rounds and a final point test. -/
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
variable (D : Run (Perm α) A B)
variable (h : PointCode.Packet D l n c ε) (u : P.gen A = ↑H.S) (a : Ink α) (K : Stage Q)

def complete : Recorded α l n c ε (State (Perm α)) :=
  if v : Q.gen B = ↑K.S then
    let d := (expand law w count room D h P Q).cast u v
    let e := d.filterPoints law w count room a
    ⟨e.current.map.write (S := H.S) (T := K.S),e.book⟩
  else ⟨none,Book.empty⟩

theorem complete_iff (f : Perm α) :
    Has (complete law w count room D h u a K).value f ↔ Has (D.complete u a K) f := by
  unfold complete Run.complete
  split
  next v =>
    let d := (expand law w count room D h P Q).cast u v
    let e := (D.expanded P Q Run.member Run.member_ok).changeSets u v
    change Has ((d.filterPoints law w count room a).current.map.write (S := H.S) (T := K.S)) f ↔ _
    rw [Motion.write_iff,Motion.write_iff]
    refine and_congr_left fun _ => ?_
    change (d.filterPoints law w count room a).current.Reads f ↔
      (e.tint Run.member Run.member_ok a).Reads f
    rw [Pass.filter_reads,Run.reads_tint]
    simp only [d,e,Pass.cast,Run.reads_change,expand_reads,Run.expanded_iff]
  exact Iff.rfl

theorem complete_count :
    (complete law w count room D h u a K).book.tries = 0 ∧
      (complete law w count room D h u a K).book.calls.length ≤ n+2 := by
  unfold complete
  split
  · have i := build_count law w count room D h P Q (Nat.card α + 1)
    have b : Nat.card α ≤ n := Nat.card_eq_fintype_card.trans_le count
    simp only [Pass.filterPoints,Pass.cast,expand,Book.add,Book.one,List.length_append,
      List.length_cons,List.length_nil,i.1,i.2,zero_add,add_zero,true_and]
    omega
  exact ⟨rfl,Nat.zero_le _⟩

end QIso.KnownSweep

