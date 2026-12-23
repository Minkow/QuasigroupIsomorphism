import Quasigroup.TallyItems
import Quasigroup.MillerCount

/-! A batch stores every proposal, not only the entries sent to the recursive driver. A prefix cost counts preparatory assignments, tickets and pairs of points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
variable {l : List Axis.{u}}
omit [Fintype α]

def allowance (n z : ℕ) := 1+(cap n z+cap n z)+cap n z*load n z

structure Batch (D : Config P) (Q : Table α) where
  setup : ℕ
  raw : List (Item D Q)

namespace Batch
variable (B : Batch D Q)

def spent := 1+B.setup+(B.raw.map Item.charge).sum

def log := B.raw.flatMap Item.log

def release (k : ℕ) :=
  let l := B.raw.map Item.value
  if l.length ≤ k then l else []

def Good (s : Stack.Scale) (l : List Axis.{u}) (n z : ℕ) :=
  B.setup ≤ cap n z+cap n z ∧ B.raw.length ≤ cap n z ∧
    ∀ a ∈ B.raw, Item.Good s l n z a

theorem bound (h : B.Good s l n z) : B.spent ≤ allowance n z ∧
    ∀ c ∈ B.log, priced s l n z c := by
  refine ⟨Nat.add_le_add (Nat.add_le_add_left h.1 _)
    ((Miller.Count.sum B.raw Item.charge (fun a u => (h.2.2 a u).1)).trans
      (Nat.mul_le_mul_right _ h.2.1)),?_⟩
  intro c e
  obtain ⟨a,u,w⟩ := List.mem_flatMap.mp e
  exact (h.2.2 a u).2 c w

theorem length : B.log.length ≤ B.spent := by
  rw [log,List.length_flatMap,spent]
  refine le_trans (List.sum_le_sum (g := Item.charge) ?_) (Nat.le_add_left _ _)
  intro i _
  dsimp [Item.charge]
  omega

def empty : Batch D Q := ⟨0,[]⟩

theorem zero : (empty (D := D) (Q := Q)).Good s l n z :=
  ⟨Nat.zero_le _,Nat.zero_le _,fun _ m => (List.not_mem_nil m).elim⟩

end Batch

end QIso.Follow.Tally

