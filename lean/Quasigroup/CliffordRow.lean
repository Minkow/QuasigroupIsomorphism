import Quasigroup.CliffordFilter

/-! Present the subgroup intrinsic to one primitive image as a priced row of the simultaneous restriction. All undeleted columns really are the selected groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type t} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

variable (q : Filtered Q m) (f : G →* Q.Marginal) (r : Peel m ⊤ f.range)

def row (q : Filtered Q m) (f : G →* Q.Marginal) (r : Peel m ⊤ f.range) :
    Block.{t,v} G m where
  P := Q.Marginal
  view := f
  boundary := r
  R := retained Q m
  step := attained _ _
  tag := q.imp And.left (fun h => ⟨h.quasi,h.high⟩)

theorem paid (cut : m ≤ p^(l^2)) :
    Block.Paid p l 6 Q.a (row q f r) := by
  refine ⟨?_,?_⟩
  · rw [sq]
    exact Q.slotTrack.order Q.slot_short
  rcases q with ⟨e,h⟩|u
  · right
    rw [pow_add]
    exact ⟨e,h.trans (Nat.mul_le_mul_right _ cut)⟩
  left
  change Nat.card (center (retained Q m)) * (retained Q m).index ≤ _
  rw [show 6*Q.a = Q.a+5*Q.a by omega,pow_add]
  exact Nat.mul_le_mul u.scalars.le u.index

theorem live_of_row (a : (row q f r).R ≠ ⊥) : Live Q m :=
  q.resolve_left (fun t => a t.1)

theorem Live.full_cost (h : Live Q m) : Nat.card (center (retained Q m)) *
    (retained Q m).index ≤ p^(6*Q.a) := by
  rw [show 6*Q.a = Q.a+5*Q.a by omega,pow_add]
  exact Nat.mul_le_mul h.scalars.le h.index

end QIso.Clifford

