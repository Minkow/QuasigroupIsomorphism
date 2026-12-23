import Quasigroup.SummandShifts

/-! A binary shift increases a set of density at most one half by a factor of at least three halves. All comparisons use cardinalities. -/
set_option autoImplicit false
namespace QIso.Summands
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) (S : Finset X) (L : List X) {W l d p s r k j : ℕ}

def fibers (x : X) := (S ×ˢ S).filter fun z => z.1-z.2=x

omit [Fintype X] in
theorem overlap (x : X) :
    2*S.card ≤ (twice S x).card + (fibers S x).card := by
  let N := S.image fun y => y+x
  have h : (S ∩ N).card ≤ (fibers S x).card := by
    apply card_le_card_of_injOn (fun y => (y,y-x))
    · intro y e
      obtain ⟨a,b⟩ := mem_inter.mp e
      obtain ⟨z,w,rfl⟩ := mem_image.mp b
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a,by simpa⟩,by simp⟩
    exact fun _ _ _ _ eq => congrArg Prod.fst eq
  have v : N.card = S.card := card_image_of_injective _ (fun _ _ e => add_right_cancel e)
  have w := card_union_add_card_inter S N
  change 2*S.card ≤ (S ∪ N).card + _
  omega

theorem collision : ∑ x, (fibers S x).card = S.card*S.card := by
  simpa [fibers] using
    (sum_card_fiberwise_eq_card_filter (S ×ˢ S) univ (fun z => z.1-z.2))

theorem grows (v : 2*S.card ≤ Fintype.card X) :
    ∃ x, 3*S.card ≤ 2*(twice S x).card := by
  have c : ∑ x, 2*(fibers S x).card ≤ ∑ _ : X, S.card := by
    rw [← mul_sum,collision,← mul_assoc,sum_const,smul_eq_mul,card_univ]
    exact Nat.mul_le_mul_right _ v
  obtain ⟨x,_,u⟩ := exists_le_of_sum_le univ_nonempty c
  exact ⟨x,by have h := overlap S x; omega⟩

def grow (xs : List X) : X :=
  (xs.find? fun x => decide (3*S.card ≤ 2*(twice S x).card)).getD 0

theorem change (xs : List X) (all : ∀ x, x ∈ xs) (v : 2*S.card ≤ Fintype.card X) :
    3*S.card ≤ 2*(twice S (grow S xs)).card := by
  unfold grow
  cases h : xs.find? (fun x => decide (3*S.card ≤ 2*(twice S x).card)) with
  | some a =>
    have u := List.find?_some h
    exact of_decide_eq_true u
  | none =>
    obtain ⟨x,u⟩ := grows S v
    exact (List.find?_eq_none.mp h x (all x) (decide_eq_true u)).elim

end QIso.Summands

