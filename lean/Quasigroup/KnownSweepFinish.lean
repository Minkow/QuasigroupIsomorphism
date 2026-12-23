import Quasigroup.KnownSweepWalk

/-! Simultaneous correctness and bounds on all attempts, position comparisons and inner work for a complete ordinary extension. -/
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

theorem finish_count :
    (finish law w count room guide o cert).book.tries ≤ guide.list.length*n ∧
    (finish law w count room guide o cert).book.calls.length ≤ guide.list.length*(n*(n+2))+2 := by
  let d := walk law w count room guide o cert guide.list
  have b := renew_count law w count room d.sheet (inherited w count guide o cert guide.list d)
    (Agenda.expand K T) (Guide.paint o S T a)
  have v := walk_count law w count room guide o cert guide.list
  simp only [finish,Book.add,List.length_append,repeated]
  exact ⟨(Nat.add_le_add v.1 b.1.le).trans_eq (Nat.add_zero _),(Nat.add_le_add v.2 b.2).trans_eq (by ring)⟩

theorem finish_work :
    ((finish law w count room guide o cert).book.work : ℝ) ≤
      ((guide.list.length*(n*(n+2))+2 : ℕ) : ℝ) * cost n c ε :=
  (finish law w count room guide o cert).book.cap.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (finish_count law w count room guide o cert).2)
      (by unfold cost; positivity))

theorem finish_permits (f : Perm α) :
    (finish law w count room guide o cert).sheet.permits f ↔ (guide.extend o).permits f := by
  rw [Sheet.permits,Sheet.permits,finish_ink,(finish law w count room guide o cert).same]

end QIso.KnownSweep

