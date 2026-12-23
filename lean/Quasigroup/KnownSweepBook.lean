import Quasigroup.KnownSweepLog

/-! A ledger stores every actual input, all proposal attempts, and the amount returned by the comparison algorithm. Concatenation adds the amounts even when the latter computation fails. -/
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

structure Book (α : Type u) [Fintype α] (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) where
  calls : List (Call α)
  tries : ℕ
  work : ℕ
  paid : ∀ j ∈ calls, Allocation l n c ε j.input
  cap : (work : ℝ) ≤ calls.length * cost n c ε

namespace Book

def empty : Book α l n c ε :=
  ⟨[],0,0,fun _ h => (List.not_mem_nil h).elim,by simp⟩

def one (j : Call α) (p : Allocation l n c ε j.input) (x : Output (goal j) n c ε) :
    Book α l n c ε :=
  ⟨[j],0,x.costSoFar,by simpa using p,by simpa using x.bounded⟩

def add (x y : Book α l n c ε) : Book α l n c ε :=
  ⟨x.calls ++ y.calls,x.tries+y.tries,x.work+y.work,
    fun j m => (List.mem_append.mp m).elim (x.paid j) (y.paid j),by
      rw [Nat.cast_add,List.length_append,Nat.cast_add,add_mul]
      exact add_le_add x.cap y.cap⟩

def attempt (x : Book α l n c ε) : Book α l n c ε := {x with tries := x.tries+1}

def merge : List (Book α l n c ε) → Book α l n c ε
  | [] => empty
  | x::xs => x.add (merge xs)

theorem merge_bound {I : Type v} (f : I → Book α l n c ε)
    {r k : ℕ} (hi : ∀ i, (f i).tries ≤ r ∧ (f i).calls.length ≤ k) (L : List I) :
    (merge (L.map f)).tries ≤ L.length*r ∧ (merge (L.map f)).calls.length ≤ L.length*k := by
  induction L with
  | nil => simp [merge,empty]
  | cons x L ih =>
    simp only [List.map_cons,merge,add,List.length_append,List.length_cons,add_mul,one_mul]
    have t := hi x
    constructor <;> omega

end Book

structure Recorded (α : Type u) [Fintype α] (l : List Axis.{u}) (n c : ℕ) (ε : ℝ)
    (β : Type v) where
  value : β
  book : Book α l n c ε

end QIso.KnownSweep

