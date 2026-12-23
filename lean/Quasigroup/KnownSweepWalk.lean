import Quasigroup.KnownSweepCheckpoint

/-! The root list is processed sequentially. Each new proposal starts at the sheet actually produced by the preceding suffix. -/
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
open Agenda
variable {I : Type v} {S : Finset H.Orbits} {T : Finset K.Orbits} {stage : Stack.Scale}
    (guide : Guide H K S T a I) (o : Sheet H K)
    (cert : PointCode.Record o l (((tableZ n ε ^ 6:ℕ):ℝ)*Real.logb 2 n))
    (r : List I)
set_option maxHeartbeats 3900000

theorem walk_count :
    (walk law w count room guide o cert r).book.tries ≤ r.length*n ∧
    (walk law w count room guide o cert r).book.calls.length ≤ r.length*(n*(n+2))+1 := by
  induction r with
  | nil =>
    have b := renew_count law w count room o cert (Names.portion K guide.dst [])
      (Guide.paint o S T a)
    simp only [List.length_nil,zero_mul,zero_add]
    exact ⟨b.1.le,b.2⟩
  | cons i r ih =>
    let d := walk law w count room guide o cert r
    have b := single_count law w count room d.sheet (inherited w count guide o cert r d)
      (Names.point H guide.src i) (H' := Names.portion H guide.src (i::r))
      (Names.inserting H guide.src r i (Names.point_in H guide.src i))
      (Names.portion K guide.dst (i::r)) (Guide.paint o S T a)
    rw [walk]
    simp only [insertPoint,Book.add,List.length_append,List.length_cons,Nat.succ_mul]
    exact ⟨Nat.add_le_add ih.1 b.1,(Nat.add_le_add ih.2 b.2).trans_eq (by ring)⟩

def finish : StageResult (guide.extend o) l n c ε := by
  let d := walk law w count room guide o cert guide.list
  let t := repeated law w count room d.sheet (inherited w count guide o cert guide.list d)
    (Agenda.expand K T) (Guide.paint o S T a) (H' := Agenda.expand H S) guide.fills
  refine ⟨t.value,?_,d.book.add t.book⟩
  intro f
  simp only [t,repeated_iff,d.same,Guide.checkpoint,Guide.extend,Names.finish,Problem.unchanged_iff]

theorem finish_ink :
    (finish law w count room guide o cert).sheet.ink = (guide.extend o).ink := rfl

end QIso.KnownSweep

