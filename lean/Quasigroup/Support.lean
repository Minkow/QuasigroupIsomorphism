import Quasigroup.Cover
import Mathlib.Data.Fintype.Powerset

/-!
# Generating roots and charging components (§§7–8)

The support estimate is point-weighted, so it remains true for unequal
batch sizes. The two end uses are moving points of a permutation group
and components of a nonabelian solution kernel.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace QIso.Table
universe u v w
variable {α : Type u} [Fintype α] [DecidableEq α] (P : Table α)

def generated (A : Finset α) : Finset α := (Set.toFinite (P.gen (A : Set α))).toFinset

omit [DecidableEq α] in
@[simp] theorem in_generated (A : Finset α) (x : α) : x ∈ P.generated A ↔ x ∈ P.gen (A : Set α) :=
  Set.Finite.mem_toFinset _

omit [DecidableEq α] in
theorem generated_closed (A : Finset α) : P.Closed (P.generated A : Set α) := by
  intro x y hx hy
  exact (P.in_generated _ _).mpr (P.gen_closed _ ((P.in_generated _ _).mp hx)
    ((P.in_generated _ _).mp hy))

/-- With S already known, at most log₂(n/|S|) additional generators
are needed. The integer formulation includes the empty base. -/
theorem root_count (S : Finset α) :
    ∃ R : Finset α, P.generated (S ∪ R) = univ ∧ 2^R.card*S.card ≤ Fintype.card α := by
  let good := fun R : Finset α => 2^R.card*S.card ≤ (P.generated (S ∪ R)).card
  let choices := univ.filter good
  have empty : good ∅ := by
    simp only [good, card_empty, pow_zero, one_mul, union_empty]
    exact card_le_card fun x hx => (P.in_generated _ _).mpr (P.seed _ hx)
  obtain ⟨R, hr, maxR⟩ := exists_max_image choices Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, empty⟩⟩
  have gr := (mem_filter.mp hr).2
  refine ⟨R, ?_, gr.trans (card_le_univ _)⟩
  apply eq_univ_iff_forall.mpr
  intro x
  by_contra miss
  have nx : x ∉ R :=
    fun h => miss ((P.in_generated _ _).mpr (P.seed _ (mem_union_right _ h)))
  have hx : x ∈ P.generated (S ∪ insert x R) :=
    (P.in_generated _ _).mpr (P.seed _ (mem_union_right _ (mem_insert_self _ _)))
  have mono : P.generated (S ∪ R) ⊆ P.generated (S ∪ insert x R) := by
    intro z hz
    exact (P.in_generated _ _).mpr
      (P.gen_mono (coe_subset.mpr (union_subset_union (Subset.refl _) (subset_insert _ _)))
        ((P.in_generated _ _).mp hz))
  have doubled := P.doubling _ _ (P.generated_closed _) (P.generated_closed _) mono hx miss
  have next : good (insert x R) := by
    unfold good
    rw [card_insert_of_notMem nx, pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 gr).trans doubled
  have le := maxR _ (mem_filter.mpr ⟨mem_univ _, next⟩)
  rw [card_insert_of_notMem nx] at le
  omega

/-- A multiplicative permutation with a moved point cannot have
more than half the points fixed. -/
theorem moves_half (e : Equiv.Perm α) (iso : P.Iso P e) (x : α) (hx : e x ≠ x) :
    Fintype.card α ≤ 2*(univ.filter fun y => e y ≠ y).card := by
  apply P.support_half _ x
  intro y hy
  have ey : e y = y := by simpa using hy
  refine mem_filter.mpr ⟨mem_univ _, fun h => hx ?_⟩
  rw [iso, ey] at h
  exact (P.right y).injective h

variable {ι : Type v} [Fintype ι] [Nonempty α]
omit [Nonempty α] in
/-- Sum the charge first by components, then by individual points. -/
theorem support_sum (A : ι → Finset α) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (moved : ∀ i, ∃ x, ∀ y ∉ A i, P.mul x y ∈ A i) :
    (Fintype.card α : ℝ) * ∑ i, w i ≤
      2 * ∑ x, ∑ i, if x ∈ A i then w i else 0 := by
  rw [mul_sum, sum_comm (f := fun x i => if x ∈ A i then w i else 0), mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨x, h⟩ := moved i
  have hc : (Fintype.card α : ℝ) ≤ 2 * (A i).card := by exact_mod_cast P.support_half _ x h
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (hw i)

theorem weighted_charge (A : ι → Finset α) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (moved : ∀ i, ∃ x, ∀ y ∉ A i, P.mul x y ∈ A i)
    (b : ℝ) (cap : ∀ x, (∑ i, if x ∈ A i then w i else 0) ≤ b) :
    ∑ i, w i ≤ 2*b := by
  have hn : (0:ℝ) < Fintype.card α := by positivity
  apply le_of_mul_le_mul_left _ hn
  apply (P.support_sum A w hw moved).trans
  have sum := sum_le_sum (s := univ) fun x _ => cap x
  rw [sum_const, card_univ, nsmul_eq_mul] at sum
  linarith

/-- An explicit version of the 2cd bound. The available dimensions
may be split in any chronological order. -/
theorem telescope {N : ℕ} {c d : ℝ} (A : ι → Finset α) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (moved : ∀ i, ∃ x, ∀ y ∉ A i, P.mul x y ∈ A i)
    (budget : α → ℕ → ℝ) (start : ∀ x, budget x 0 ≤ c*d)
    (finish : ∀ x, 0 ≤ budget x N)
    (use : ∀ x, (∑ i, if x ∈ A i then w i else 0) ≤
      ∑ j ∈ range N, (budget x j - budget x (j+1))) :
    ∑ i, w i ≤ 2*(c*d) := by
  apply P.weighted_charge A w hw moved
  intro x
  have h := use x
  rw [sum_range_sub'] at h
  linarith [start x, finish x]

end QIso.Table
