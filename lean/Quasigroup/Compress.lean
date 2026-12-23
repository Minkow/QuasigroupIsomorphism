import Quasigroup.Support

/-! Each bounded batch contributes at most c new generators. They
can be chosen from the batch itself. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Table
open Finset
universe u
variable {α : Type u} [Fintype α] [DecidableEq α] (P : Table α)

omit [DecidableEq α] in
theorem size_gen (B : Finset α) : (P.generated B).card = (P.gen ↑B).ncard := by
  rw [← Set.ncard_coe_finset (P.generated B)]
  exact congrArg Set.ncard (Set.ext fun x => P.in_generated B x)

theorem compress (S : Finset α) (B : Set α) (c : ℕ) (pos : 0 < S.card)
    (small : (P.gen (↑S ∪ B)).ncard ≤ S.card*2^c) :
    ∃ R : Finset α, (↑R : Set α) ⊆ B ∧ R.card ≤ c ∧ P.gen (↑S ∪ ↑R) = P.gen (↑S ∪ B) := by
  let eligible (R : Finset α) :=
    (↑R : Set α) ⊆ B ∧ 2^R.card*S.card ≤ (P.generated (S ∪ R)).card
  have base : eligible ∅ := by
    refine ⟨by simp,?_⟩
    simp only [card_empty,pow_zero,one_mul,union_empty]
    exact card_le_card fun _ hx => (P.in_generated _ _).mpr (P.seed _ hx)
  obtain ⟨R,t,maxR⟩ := exists_max_image (univ.filter eligible) Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,base⟩⟩
  obtain ⟨inside,weight⟩ := (mem_filter.mp t).2
  have le : P.gen (↑S ∪ ↑R) ⊆ P.gen (↑S ∪ B) :=
    P.gen_mono (Set.union_subset_union (Set.Subset.refl _) inside)
  refine ⟨R,inside,?_,Set.Subset.antisymm le ?_⟩
  · rw [P.size_gen,coe_union] at weight
    rw [mul_comm] at small
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_mul_le_mul_right (weight.trans ((Set.ncard_le_ncard le).trans small)) pos)
  apply P.gen_le (P.gen_closed _)
  refine Set.union_subset (Set.subset_union_left.trans (P.seed _)) ?_
  intro x hx
  by_contra miss
  have a : x ∉ P.generated (S ∪ R) := by rwa [P.in_generated,coe_union]
  have ne : x ∉ R := fun h => a
    ((P.in_generated _ _).mpr (P.seed _ (mem_union_right _ h)))
  have bx : x ∈ P.generated (S ∪ insert x R) :=
    (P.in_generated _ _).mpr (P.seed _ (mem_union_right _ (mem_insert_self _ _)))
  have mono : P.generated (S ∪ R) ⊆ P.generated (S ∪ insert x R) := by
    intro y hy
    rw [P.in_generated] at hy ⊢
    exact P.gen_mono (coe_subset.mpr (union_subset_union (Subset.refl _) (subset_insert _ _))) hy
  have h := P.doubling _ _ (P.generated_closed _) (P.generated_closed _) mono bx a
  have more : eligible (insert x R) := by
    refine ⟨by rw [coe_insert]; exact Set.insert_subset hx inside,?_⟩
    rw [card_insert_of_notMem ne,pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left 2 weight).trans h
  have e := maxR _ (mem_filter.mpr ⟨mem_univ _,more⟩)
  rw [card_insert_of_notMem ne] at e
  omega

end QIso.Table
