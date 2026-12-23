import Quasigroup.LocalTasks

/-! Each subproblem uses the surviving representative and generators.
A rejection stops the branch immediately. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
open Glue

structure Outcome (G : Type u) where
  state : State G
  nodes : ℕ
  leaves : ℕ

abbrev Routine (G : Type u) (X : Type v) := G → List G → List X → Outcome G

def idle (s : State G) : Outcome G := ⟨s,0,0⟩

def thenRun (p q : Outcome G) : Outcome G :=
  ⟨q.state,p.nodes+q.nodes,p.leaves+q.leaves⟩

def sequence (f : Routine G X) : State G → List (List X) → Outcome G
  | s, [] => idle s
  | none, _::_ => idle none
  | some (r,T), V::Vs =>
    let p := f r T V
    thenRun p (sequence f p.state Vs)

def shrink (member : G → List G → Bool) (s : State G) : State G :=
  s.map fun t => (t.1,select member t.2)

def economical (member : G → List G → Bool) (f : Routine G X) : Routine G X :=
  fun u S U =>
    let a := f u (select member S) U
    ⟨shrink member a.state,a.nodes,a.leaves⟩

def gather (out : List (Outcome G)) : Outcome G :=
  ⟨Records.join (out.map Outcome.state), 1 + (out.map Outcome.nodes).sum,
    (out.map Outcome.leaves).sum⟩

def branch (f : Routine G X) (u : G) (B : Plan G X) (t : G) : Outcome G :=
  sequence f (some (u*t,B.ker)) B.parts

def divide (f : Routine G X) (u : G) (B : Plan G X) :=
  gather (B.reps.map (branch f u B))

variable [DecidableEq X]

def alive (U : List X) (k : ℕ) := 0 < U.toFinset.card ∧ U.toFinset.card ≤ k

structure Works (P : X → G → Prop) (β n : ℕ) (f : Routine G X) : Prop where
  result : ∀ u S U, Invariant S U.toFinset → Bound S X β n → alive U n →
    (reply (f u S U).state).Correct (GoalAt P u S U)
  nodes : ∀ u S U, Invariant S U.toFinset → Bound S X β n → alive U n →
    (f u S U).nodes ≤ n*U.toFinset.card^(β+1)
  leaves : ∀ u S U, Invariant S U.toFinset → Bound S X β n → alive U n →
    (f u S U).leaves ≤ U.toFinset.card^(β+1)

variable {member : G → List G → Bool} (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s)
include ok

theorem shrink_eq (s : State G) (g : G) :
    (reply (shrink member s)).denotes g ↔ (reply s).denotes g := by
  match s with
  | none => exact Iff.rfl
  | some (u,S) =>
    change g ∈ coset u (groupOf (select member S)) ↔ g ∈ coset u (groupOf S)
    rw [Short.generates ok]

theorem short_reply [Finite G] (s : State G) {u : G} {T : List G}
    (e : shrink member s = some (u,T)) : 2^T.length ≤ Nat.card G := by
  cases s with
  | none => contradiction
  | some t =>
    have same : select member t.2 = T := (Prod.mk.inj (Option.some.inj e)).2
    rw [←same]
    exact (short ok _).trans (Nat.card_le_card_of_injective _ Subtype.val_injective)

end QIso.Soluble
