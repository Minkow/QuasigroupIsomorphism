import Quasigroup.ReturnSets
import Quasigroup.ReturnExclusion

/-! Removing the short rows loses at most half the pairs once the popular incidence count reaches the test threshold. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) {W l d p s : ℕ}
variable {D E L b τ ε : ℝ}

omit [Fintype X] in
theorem choice_count (x : X) : push A (ind B) x = num (first A B x) :=
  (num_sum A (fun a => x-a ∈ B)).symm

theorem by_row (C : Finset X) :
    hits A C (hot A B K) = ∑ b ∈ C, num (second A B K b) :=
  (exposure A C (hot A B K)).trans (sum_congr rfl fun b _ =>
    congrArg num (by ext x; simp [nextTo,second]))

theorem discard :
    hits A B (hot A B K) - hits A (keep A B K) (hot A B K) ≤ num B * K := by
  let U := keep A B K
  have sub : U ⊆ B := filter_subset _ _
  rw [by_row,by_row,← sum_sdiff_eq_sub sub]
  have low (x) (h : x ∈ B \ U) : num (second A B K x) ≤ K := by
    obtain ⟨m,v⟩ := mem_sdiff.mp h
    apply Nat.cast_le.mpr
    have t : ¬ K ≤ (second A B K x).card :=
      fun y => v ((in_keep _ _ _).mpr ⟨m,y⟩)
    exact le_of_not_ge t
  exact (few low).trans (mul_le_mul_of_nonneg_right (num_mono sdiff_subset)
    (Nat.cast_nonneg _))

theorem retained (h : 2*(K:ℝ) ≤ L*num A)
    (e : L*num B*num A ≤ hits A B (hot A B K)) :
    hits A B (hot A B K) ≤ 2*hits A (keep A B K) (hot A B K) := by
  linarith [mul_le_mul_of_nonneg_right h (num_zero B),discard A B K]

structure Stable (D b : ℝ) : Prop where
  few : ∀ x ∈ rareSum A B K, num (first A B x) ≤ D
  columns : ∀ x ∈ hot A B K, b*num A ≤ num (first A B x)
  rows : ∀ x ∈ keep A B K, b*num A ≤ num (second A B K x)

variable {A B K}
theorem Stable.columns_bound (h : Stable A B K D b) :
    num (hot A B K)*(b*num A) ≤ hits A B (hot A B K) := by
  refine many fun x u => ?_
  rw [choice_count]
  exact h.columns x u

theorem Stable.rows_bound (h : Stable A B K D b) :
    num (keep A B K)*(b*num A) ≤ hits A B (hot A B K) := by
  rw [by_row]
  apply (many h.rows).trans
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => num_zero _

end QIso.Returns

