import Quasigroup.PointForce

/-! Test pairs only after stabilization. If each small pair still has
a small joint closure then the union of all small classes is closed.
It contains the generators and hence the whole table. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}

variable {S D : Set α} {E : Setoid α} {m : ℕ} {x y : α}

def Small (P : Table α) (S : Set α) (E : Setoid α) (m : ℕ) (x : α) :=
  (P.gen (S ∪ block E x)).ncard ≤ m

structure Escape (P : Table α) (S : Set α) (E : Setoid α) (m : ℕ) (x y : α) : Prop where
  left : Small P S E m x
  right : Small P S E m y
  large : m < (P.gen (S ∪ block E x ∪ block E y)).ncard

variable [Finite α]

omit [Finite α] in
theorem Escape.outside (r : Escape P S E m x y) (p : Permanent S E) :
    x ∉ S ∧ y ∉ S ∧ ¬E x y := by
  have h := r.large
  refine ⟨fun a => ?_,fun b => ?_,fun e => ?_⟩
  · rw [p.at_root a,Set.union_self] at h
    exact h.not_ge r.right
  · rw [p.at_root b,Set.union_eq_self_of_subset_right Set.subset_union_left] at h
    exact h.not_ge r.left
  rw [block_eq e,Set.union_eq_self_of_subset_right Set.subset_union_right] at h
  exact h.not_ge r.right

theorem Small.of_subset {T : Set α} (h : S ∪ block E x ⊆ P.gen T) (bound : (P.gen T).ncard ≤ m) :
    Small P S E m x :=
  (Set.ncard_le_ncard (P.gen_le (P.gen_closed _) h)).trans bound

theorem Regular.dichotomy (r : Regular P S E) (p : Permanent S E)
    (generated : P.gen D = Set.univ) (starts : ∀ x ∈ D, Small P S E m x) :
    (∃ x y, Escape P S E m x y) ∨ ∀ x, Small P S E m x := by
  by_cases bad : ∃ x y, Escape P S E m x y
  · exact Or.inl bad
  have cl : P.Closed {x | Small P S E m x} := by
    intro x y hx hy
    let T := S ∪ block E x ∪ block E y
    have low : (P.gen T).ncard ≤ m := le_of_not_gt fun h => bad ⟨x,y,hx,hy,h⟩
    have old : S ⊆ P.gen T :=
      (Set.subset_union_left.trans Set.subset_union_left).trans (P.seed _)
    exact Small.of_subset (Set.union_subset old (r.forces p .product (P.gen_closed T) old
      ((Set.subset_union_right.trans Set.subset_union_left).trans (P.seed _))
      (Set.subset_union_right.trans (P.seed _)))) low
  exact Or.inr (fun x => P.gen_le cl (fun y => starts y) (by rw [generated]; trivial : x ∈ P.gen D))

omit [Finite α] in
theorem once (P : Table α) (S : Set α) (E : Setoid α) (m : ℕ) [Fintype α]
    (keep : Permanent S E) (generated : P.gen D = Set.univ)
    (starts : ∀ x ∈ D, Small P S E m x) :
    (∃ x y, Escape P S (final P S E) m x y) ∨ ∀ x, Small P S (final P S E) m x := by
  apply (final_regular P S E).dichotomy (keep.round P _) generated
  intro x hx
  have le : block (final P S E) x ⊆ block E x := fun _ a => finer P S E _ a
  exact (Set.ncard_le_ncard (P.gen_mono (Set.union_subset_union (Set.Subset.refl _) le))).trans
    (starts x hx)

end QIso.Glue
