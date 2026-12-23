import Quasigroup.GrowFinite
import Mathlib.Data.Fintype.Card

/-! Flood fill for a finite graph, with the equality test performed after each expansion. -/
set_option autoImplicit false
namespace QIso.Cluster
open Finset
universe u v w t s i j

open Soluble
variable {Z : Type u} [Fintype Z] [DecidableEq Z] (e : Z → Z → Bool)

def expand (S : Finset Z) :=
  S ∪ univ.filter fun u => ∃ v ∈ S, e u v = true ∨ e v u = true

def reach (a : Z) := growSet (expand e) (Fintype.card Z) {a}

theorem final (a : Z) : expand e (reach e a) = reach e a :=
  (stable_growth (expand e) (D := univ) (fun _ => True)
    (fun _ _ => subset_univ _) (fun _ _ => subset_union_left)
    (fun _ _ => trivial) (a := {a}) trivial (Fintype.card Z)
    (by rw [card_univ]; exact Nat.le_add_left _ _)).2

theorem reachable {a x : Z} (h : x ∈ reach e a) :
    Relation.EqvGen (fun u v => e u v = true) a x := by
  let P := fun S : Finset Z => ∀ x ∈ S, Relation.EqvGen (fun u v => e u v = true) a x
  have init : P {a} := by
    intro z hz
    rw [mem_singleton] at hz
    rw [hz]; exact .refl _
  have step : ∀ S, P S → P (expand e S) := by
    intro S u z hz
    rcases mem_union.mp hz with w|w
    · exact u _ w
    obtain ⟨v,m,hv⟩ := (mem_filter.mp w).2
    refine .trans _ _ _ (u _ m) ?_
    exact hv.elim (fun s => .symm _ _ (.rel _ _ s)) (fun s => .rel _ _ s)
  exact growth_invariant (expand e) P step init _ x h

theorem reach_eq {a x y : Z} (t : Relation.EqvGen (fun u v => e u v = true) x y) :
    x ∈ reach e a ↔ y ∈ reach e a := by
  induction t with
  | rel i j h =>
    constructor
    · intro v
      rw [← final]
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,i,v,Or.inr h⟩))
    intro w
    rw [← final]
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,j,w,Or.inl h⟩))
  | refl i => rfl
  | symm i j t ih => exact ih.symm
  | trans i j k t s ih jh => exact ih.trans jh

theorem reach_iff {a x : Z} :
    x ∈ reach e a ↔ Relation.EqvGen (fun u v => e u v = true) a x :=
  ⟨reachable e,fun h => (reach_eq e h).mp
    (growth_invariant (expand e) (fun S => a ∈ S) (fun _ v => mem_union.mpr (Or.inl v))
      (mem_singleton_self a) (Fintype.card Z))⟩

end QIso.Cluster

