import Quasigroup.FlagRunRoot
import Quasigroup.StackOutput

/-! Run the actual branching instructions to the fixed depth. Count every node and the generator terms before final compression. A single merge at the root suffices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}
variable [Fintype I]
variable {p : Limits} {s : View A} {c e : X → Z}
namespace Plan
variable (P : Plan A c e p) (D : P.Data)

def tree (s : View A) := Stack.run (P.script D) (3*p.d+1) s

def answer (s : View A) := Soluble.shrink (member A) (Stack.combine (P.tree D s))

variable (r : p.Ready A (Nat.card X))
include r

theorem complete (s : View A) :
    ((P.tree D s).nodes : ℝ) ≤ 2^(23*p.budget*p.d) ∧
    ∀ g, s.solution c e g ↔ ∃ y ∈ Stack.collect (P.tree D s), Stack.represents y g :=
  FlagBudget.run_all (P.cost D) r.floor (P.spec D) s (s.flags.total.trans_le r.bits)

theorem correct (s : View A) : (s.goal c e).Matches (P.answer D s) := by
  rw [Records.matches_iff,answer]
  intro g
  rw [Soluble.shrink_eq (member_iff A)]
  exact finish (Stack.combine_correct (F := s.goal c e) _ (P.complete D r s).2) g

theorem raw {u : Changes A} {L : List (Changes A)}
    (yes : Stack.combine (P.tree D s) = some (u,L)) :
    L.length+1 ≤ (P.tree D s).nodes*(p.d^2+1) := by
  refine (Stack.merged (p.d^2) ?_ yes).trans (Nat.mul_le_mul_right _
    (Stack.collect_bound (P.script D) _ _))
  intro y m
  obtain ⟨z,w⟩ := Stack.producer ((Stack.collect_iff _ _).mp m)
  exact (P z).generators (D z) r.mass w

theorem short {u : Changes A} {L : List (Changes A)}
    (yes : P.answer D s = some (u,L)) : L.length ≤ p.d^2 :=
  Wiring.short A _ r.mass yes

theorem empty (s : View A) :
    (P.tree D s).empty = true ↔ ¬∃ g, s.solution c e g := by
  rw [Search.empty_iff]
  apply not_congr
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨g,m⟩ := Stack.witnessed y
    exact ⟨g,((P.complete D r s).2 g).mpr ⟨y,(Stack.collect_iff _ _).mpr h,m⟩⟩
  rintro ⟨g,h⟩
  obtain ⟨y,m,_⟩ := ((P.complete D r s).2 g).mp h
  exact ⟨y,(Stack.collect_iff _ _).mp m⟩

theorem result : (ScalarOrbit.goal (Changes A) c e).Matches (P.answer D (start A)) := by
  rw [Records.matches_iff]
  intro g
  exact (View.unrestricted c e g).symm.trans
    ((Records.matches_iff _ _).mp (P.correct D r (start A)) g)

end Plan

end QIso.FlagRun

