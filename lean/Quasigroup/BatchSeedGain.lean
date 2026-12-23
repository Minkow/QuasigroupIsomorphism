import Quasigroup.BatchSeedScan

/-! Inserting an uncovered point strictly increases a closed subset, so its size at least doubles. This charges every nontrivial closure calculation. -/
set_option autoImplicit false
namespace QIso.BatchSeed
open Glue Grow Finset
universe u v w t
variable {α : Type u} [Fintype α] [DecidableEq α] (P : Table α)
  {k : ℕ}

namespace Valid
variable {P} {S : Finset α} {X : List α} {b : Batch α}
    (h : Valid P S X b) {x : α}

include h
theorem grow (miss : x ∉ b.span) :
    Valid P S (x::X) (enter P S x b) := by
  let T := S ∪ insert x b.roots.toFinset
  have new : x ∈ P.generated T :=
    (P.in_generated _ _).mpr (P.seed _ (mem_union_right _ (mem_insert_self _ _)))
  have mono : b.span ⊆ P.generated T := by
    rw [h.cache]
    intro y hy
    rw [P.in_generated] at hy ⊢
    exact P.gen_mono (coe_subset.mpr
      (union_subset_union (Subset.refl _) (subset_insert _ _))) hy
  have cl : P.Closed (↑b.span : Set α) := by rw [h.cache]; exact P.generated_closed _
  have dbl := P.doubling _ _ cl (P.generated_closed _) mono new miss
  rw [enter,if_neg miss,closed]
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (h.inside _ m)
  · exact List.nodup_cons.mpr
      ⟨fun e => miss (h.contains (mem_union_right _ (List.mem_toFinset.mpr e))),h.distinct⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact fun e => miss (h.contains (mem_union_left _ e))
    exact h.outside y m
  · simp only [List.toFinset_cons]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact new
    exact mono (h.covered y m)
  · simp only [List.length_cons,pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 h.paid).trans dbl
  · exact congrArg (·+1) h.count

end Valid

theorem correct (S : Finset α) (X : List α) : Valid P S X (scan P S X) := by
  induction X with
  | nil => exact empty P S
  | cons x X ih =>
    rw [scan]
    by_cases h : x ∈ (scan P S X).span
    · rw [enter,if_pos h]
      exact ih.skip h
    exact ih.grow h
end QIso.BatchSeed

