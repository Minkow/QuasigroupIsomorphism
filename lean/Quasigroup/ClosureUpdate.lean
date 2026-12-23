import Quasigroup.WitnessBound

/-! A simultaneous round of the orbit closure. 'extras' is the family
of small terminal fibres supplied by the predicate tests at each
destination. The predicates may change at every round. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe v
variable {X : Type v} [DecidableEq X] [Fintype X]

/-- Both size tests at the given parameter length. -/
def Gap (m C u r : ℕ) := r ≤ C^(u+1) ∨ m ≤ C^(u+1)*r

abbrev Rows (X : Type v) := Finset X → Finset X

structure Updates (X : Type v) where
  zero : X
  thirds : X → X → Finset X
  extras : Rows X → Finset X → Finset (Finset X)

namespace Updates
variable (U : Updates X) (A : Finset X) (C s : ℕ) (F : Rows X)

def forward (I : Finset X) := I.biUnion fun x => I.biUnion fun y => U.thirds x y

def squeeze (S : Finset X) :=
  if S.card < s then (F S).biUnion (fun x => F (insert x S)) else ∅

def large (S : Finset X) :=
  if S.card < s then univ.filter fun y =>
    A.card ≤ C^(S.card+2)*(traceFiber A F S y).card else ∅

def small (S : Finset X) (y : X) :=
  if S.card < s ∧ C^(S.card+2)*(traceFiber A F S y).card < A.card
  then traceFiber A F S y else ∅

/-- The incoming fibre can have predecessor S itself when y already
occurs among the parameters. -/
def backward (S : Finset X) := S.biUnion fun y =>
  small A C s F (S.erase y) y ∪ small A C s F S y

def next (S : Finset X) :=
  if S.card ≤ s then
    F S ∪ U.forward (F S) ∪ S.biUnion (fun y => F (S.erase y)) ∪ squeeze s F S ∪
    large A C s F S ∪ backward A C s F S ∪ (U.extras F S).biUnion id
  else F S

def start : Rows X := fun S => insert U.zero S

def run (i : ℕ) : Rows X := (U.next A C s)^[i] U.start

theorem step (i : ℕ) : U.run A C s (i+1) = U.next A C s (U.run A C s i) :=
  Function.iterate_succ_apply' _ _ _

theorem grow (S : Finset X) : F S ⊆ U.next A C s F S := by
  rw [next]
  split
  · exact (((((subset_union_left.trans subset_union_left).trans subset_union_left).trans
      subset_union_left).trans subset_union_left).trans subset_union_left)
  · exact Subset.refl _

theorem contains (i : ℕ) (S : Finset X) : S ⊆ U.run A C s i S := by
  induction i with
  | zero => exact subset_insert _ _
  | succ i ih =>
    rw [step]
    exact ih.trans (U.grow _ _ _ _ _)

variable {U A C s F}
theorem fixed {S : Finset X} (eq : U.next A C s F = F) (size : S.card ≤ s) :
    U.forward (F S) ⊆ F S ∧ S.biUnion (fun y => F (S.erase y)) ⊆ F S ∧
    squeeze s F S ⊆ F S ∧ large A C s F S ⊆ F S ∧ backward A C s F S ⊆ F S ∧
    (U.extras F S).biUnion id ⊆ F S := by
  have subs : U.next A C s F S ⊆ F S := by rw [eq]
  simp only [next,if_pos size,union_subset_iff] at subs
  exact ⟨subs.1.1.1.1.1.2,subs.1.1.1.1.2,subs.1.1.1.2,subs.1.1.2,subs.1.2,subs.2⟩

def stable {i : ℕ} (eq : U.next A C s (U.run A C s i) = U.run A C s i) :
    Stable A s where
  F := U.run A C s i
  initial := fun _ => U.contains A C s i _
  delete := by
    intro S size y hy x hx
    exact (fixed eq size).2.1 (mem_biUnion.mpr ⟨y,hy,hx⟩)
  adjoin := by
    intro S size y hy x hx
    apply (fixed eq size.le).2.2.1
    rw [squeeze,if_pos size]
    exact mem_biUnion.mpr ⟨y,hy,hx⟩
  fibres := by
    intro S size y
    by_cases wide : A.card ≤ C^(S.card+2)*(traceFiber A (U.run A C s i) S y).card
    · left
      apply (fixed eq size.le).2.2.2.1
      rw [large,if_pos size]
      exact mem_filter.mpr ⟨mem_univ _,wide⟩
    right
    intro x hx
    apply (fixed eq ((card_insert_le y S).trans size)).2.2.2.2.1
    have small' : x ∈ small A C s (U.run A C s i) S y := by
      rw [small,if_pos ⟨size,lt_of_not_ge wide⟩]
      exact hx
    apply mem_biUnion.mpr
    refine ⟨y,mem_insert_self _ _,?_⟩
    by_cases e : y ∈ S
    · exact mem_union_right _ (by rw [insert_eq_of_mem e]; exact small')
    · exact mem_union_left _ (by rw [erase_insert e]; exact small')

end Updates
end QIso.Geometry
