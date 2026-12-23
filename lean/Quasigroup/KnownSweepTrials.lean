import Quasigroup.KnownSweepLoad

/-! A trial costs one attempt even when the proposed image immediately fails the generated-carrier test. A fresh root retains the ledgers of every image. -/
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
    (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S) (K' : Stage Q) (a : Ink α)
    (hx : x ∉ H.S)

def trial (y : {y // y ∉ K.S}) : Recorded α l n c ε (State (Perm α)) :=
  let z := complete law w count room ((Run.fromSheet o).attach hx y.property)
    ((load law count room o cert).attach hx y.property w.toWindow) u a K'
  ⟨z.value,z.book.attempt⟩

theorem trial_iff (y : {y // y ∉ K.S}) (f : Perm α) :
    Has (trial law w count room o cert x u K' a hx y).value f ↔
      f ∈ (Problem.extending o (Problem.inc x u) K' a).target.accepts ∧ f x = y.val :=
  (complete_iff law w count room ((Run.fromSheet o).attach hx y.property)
    ((load law count room o cert).attach hx y.property w.toWindow) u a K' f).trans
      (Problem.trial_iff o x u K' a hx y f)

theorem trial_count (y : {y // y ∉ K.S}) :
    (trial law w count room o cert x u K' a hx y).book.tries ≤ 1 ∧
    (trial law w count room o cert x u K' a hx y).book.calls.length ≤ n+2 := by
  have m := complete_count law w count room ((Run.fromSheet o).attach hx y.property)
    ((load law count room o cert).attach hx y.property w.toWindow) u a K'
  simp only [trial,Book.attempt,m.1,m.2,zero_add,le_refl,and_self]

def fresh : Recorded α l n c ε (State (Perm α)) :=
  let e := univ.toList.map (trial law w count room o cert x u K' a hx)
  ⟨Records.join (e.map Recorded.value),Book.merge (e.map Recorded.book)⟩

end QIso.KnownSweep

