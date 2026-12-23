import Quasigroup.KnownSweepCall

/-! Cost of replaying an existing comparison list. Membership witnesses distinguish the input at each test and repeated occurrences are charged repeatedly. -/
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

theorem list_cost {I : Type v} (items : List I) (f : I → ℕ)
    (h : ∀ i, (f i : ℝ) ≤ cost n c ε) :
    ((items.map f).sum : ℝ) ≤ items.length * cost n c ε := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (h x) ih

variable (L : List (Call α)) (alloc : ∀ j ∈ L, Allocation l n c ε j.input)

def spent : ℕ := (L.attach.map fun j =>
  (solve law w count room j.val (alloc j.val j.property)).costSoFar).sum

theorem total :
    (spent law w count room L alloc : ℝ) ≤ L.length * cost n c ε := by
  simpa only [List.length_attach] using
    list_cost L.attach _ (fun j => (solve law w count room j.val (alloc j.val j.property)).bounded)

end QIso.KnownSweep

