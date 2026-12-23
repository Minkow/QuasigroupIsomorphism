import Quasigroup.Support
import Mathlib.Data.Set.Card

/-! Select additional generators inside the requested seed. This
version only uses the size of its closure, leaving the ambient table
unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Table
open Finset
universe u
variable {α : Type u} [Fintype α] (P : Table α)

theorem local_roots (S : Finset α) (X : Set α) (incl : (↑S : Set α) ⊆ X) :
    ∃ R : Finset α, (↑R : Set α) ⊆ X ∧ X ⊆ P.gen ↑(S ∪ R) ∧
      2^R.card*S.card ≤ (P.gen X).ncard := by
  let good := fun R : Finset α => (↑R : Set α) ⊆ X ∧
    2^R.card*S.card ≤ (P.generated (S ∪ R)).card
  let choices := univ.filter good
  have empty : good ∅ := by
    simp only [good,coe_empty,Set.empty_subset,true_and,card_empty,pow_zero,one_mul,union_empty]
    exact card_le_card fun x hx => (P.in_generated _ _).mpr (P.seed _ hx)
  obtain ⟨R,hr,best⟩ := exists_max_image choices Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  obtain ⟨sub,bound⟩ := (mem_filter.mp hr).2
  refine ⟨R,sub,?_,bound.trans ?_⟩
  · intro x hx
    by_contra miss
    have nx : x ∉ R := fun h => miss (P.seed _ (mem_union_right _ h))
    have xin : x ∈ P.generated (S ∪ insert x R) :=
      (P.in_generated _ _).mpr (P.seed _ (mem_union_right _ (mem_insert_self _ _)))
    have mono : P.generated (S ∪ R) ⊆ P.generated (S ∪ insert x R) :=
      fun z hz => (P.in_generated _ _).mpr
        (P.gen_mono (coe_subset.mpr (union_subset_union (Subset.refl _) (subset_insert _ _)))
          ((P.in_generated _ _).mp hz))
    have dbl := P.doubling _ _ (P.generated_closed _) (P.generated_closed _) mono xin
      (mt (P.in_generated _ _).mp miss)
    have next : good (insert x R) := by
      refine ⟨by rw [coe_insert]; exact Set.insert_subset hx sub,?_⟩
      rw [card_insert_of_notMem nx,pow_succ',Nat.mul_assoc]
      exact (Nat.mul_le_mul_left 2 bound).trans dbl
    have le := best _ (mem_filter.mpr ⟨mem_univ _,next⟩)
    rw [card_insert_of_notMem nx] at le
    omega
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun x hx => P.gen_mono
    (by rw [coe_union]; exact Set.union_subset incl sub) ((P.in_generated _ _).mp hx))

theorem few_roots {k : ℕ} (S : Finset α) (h : S.Nonempty) (X : Set α)
    (incl : (↑S : Set α) ⊆ X) (size : (P.gen X).ncard ≤ 2^k*S.card) :
    ∃ R : Finset α, (↑R : Set α) ⊆ X ∧ X ⊆ P.gen ↑(S ∪ R) ∧ R.card ≤ k := by
  obtain ⟨R,sub,all,t⟩ := P.local_roots S X incl
  exact ⟨R,sub,all,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right (t.trans size) (Finset.card_pos.mpr h))⟩

end QIso.Table
