import Quasigroup.Budget
/-!
# Path accounting without recursion depths (§4)

Assign a call weight twice its growth, plus its launch potential if
it is still on the stack. The sum of the weights of its immediate
children is at most its own weight. Summing once over the forest
pays for both calls and launches and also bounds the number of calls.
-/
noncomputable section
set_option autoImplicit false
open Finset
namespace QIso.Budget

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℝ}

/-- A finite forest on a single execution path. Only nonroots use
parent. The actual gains of unfinished calls include their descendants. -/
structure Forest (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℝ) where
  roots : Finset ι
  parent : ι → ι
  v : ι → ℝ
  gain : ι → ℝ
  pending : Finset ι
  lower : ∀ i, 1 ≤ v i
  upper : ∀ i, v i ≤ d
  nonneg : ∀ i, 0 ≤ gain i
  shrink : ∀ i ∉ roots, v i ≤ 3/4 * v (parent i)
  completed : ∀ i ∉ pending, v i ≤ 2 * gain i
  rootMass : ∑ i ∈ roots, gain i ≤ d
  localMass : ∀ i, ∑ j ∈ univ \ roots with parent j = i, gain j ≤ gain i
  rootStack : (roots ∩ pending).card ≤ 1
  localStack : ∀ i, (((univ \ roots).filter fun j => parent j = i) ∩ pending).card ≤ 1
  stacked : ∀ i ∉ roots, i ∈ pending → parent i ∈ pending

namespace Forest
variable (F : Forest ι d)

def children (i : ι) := (univ \ F.roots).filter fun j => F.parent j = i

def weight (i : ι) := 2 * F.gain i + if i ∈ F.pending then F.v i else 0

theorem v_nonneg (i : ι) : 0 ≤ F.v i := le_trans zero_le_one (F.lower i)

theorem enough (i : ι) : F.v i ≤ F.weight i := by
  unfold weight
  split
  · linarith [F.nonneg i]
  · rename_i h
    simpa using F.completed i h

theorem weight_nonneg (i : ι) : 0 ≤ F.weight i := (F.v_nonneg i).trans (F.enough i)

theorem weight_sum (s : Finset ι) :
    ∑ i ∈ s, F.weight i = 2 * ∑ i ∈ s, F.gain i + ∑ i ∈ s ∩ F.pending, F.v i := by
  simp only [weight, sum_add_distrib, mul_sum, ← sum_filter]
  congr 2

theorem pending_charge (s : Finset ι) (b : ℝ)
    (hb : 0 ≤ b) (hc : (s ∩ F.pending).card ≤ 1)
    (hv : ∀ j ∈ s, j ∈ F.pending → F.v j ≤ b) :
    ∑ j ∈ s ∩ F.pending, F.v j ≤ b := by
  calc
    _ ≤ ∑ _ ∈ s ∩ F.pending, b := sum_le_sum fun i hi =>
      hv i (mem_inter.mp hi).1 (mem_inter.mp hi).2
    _ = ((s ∩ F.pending).card : ℝ) * b := by simp
    _ ≤ b := mul_le_of_le_one_left hb (by exact_mod_cast hc)

theorem root_bound (hd : 0 ≤ d) : ∑ i ∈ F.roots, F.weight i ≤ 3*d := by
  rw [weight_sum]
  have h := F.pending_charge F.roots d hd F.rootStack fun i _ _ => F.upper i
  linarith [F.rootMass]

theorem local_bound (i : ι) : ∑ j ∈ F.children i, F.weight j ≤ F.weight i := by
  rw [weight_sum, weight]
  apply add_le_add (mul_le_mul_of_nonneg_left (F.localMass i) (by norm_num))
  apply F.pending_charge _ _ _ (F.localStack i)
  · intro j hj h
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    have hn := (mem_sdiff.mp hj).2
    subst i
    rw [if_pos (F.stacked j hn h)]
    linarith [F.shrink j hn, F.v_nonneg (F.parent j)]
  · split
    · exact F.v_nonneg i
    · exact le_rfl

def total := ∑ i, F.v i * F.weight i

theorem parent_sum :
    ∑ j ∈ univ \ F.roots, F.v (F.parent j) * F.weight j ≤ F.total := by
  rw [← sum_fiberwise _ F.parent]
  apply sum_le_sum
  intro i _
  calc
    _ = F.v i * ∑ j ∈ F.children i, F.weight j := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    _ ≤ _ := mul_le_mul_of_nonneg_left (F.local_bound i) (F.v_nonneg i)

theorem total_bound (hd : 0 ≤ d) : F.total ≤ 12*d^2 := by
  have hr : ∑ i ∈ F.roots, F.v i * F.weight i ≤ d * (3*d) := calc
    _ ≤ ∑ i ∈ F.roots, d * F.weight i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (F.upper i) (F.weight_nonneg i)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (F.root_bound hd) hd
  have he : ∑ i ∈ univ \ F.roots, F.v i * F.weight i ≤ (3/4)*F.total := calc
    _ ≤ ∑ i ∈ univ \ F.roots, 3/4 * (F.v (F.parent i) * F.weight i) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (F.shrink _ (mem_sdiff.mp hi).2) (F.weight_nonneg i)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left F.parent_sum (by norm_num)
  have ee : (∑ i ∈ univ \ F.roots, F.v i * F.weight i) +
      ∑ i ∈ F.roots, F.v i * F.weight i = F.total := sum_sdiff (subset_univ _)
  linarith

theorem charge (hd : 0 ≤ d) :
    (∑ i, F.v i ^ 2) + (∑ i ∈ univ \ F.roots, F.v (F.parent i) * F.v i) ≤ 24*d^2 := by
  have hc : ∑ i, F.v i ^ 2 ≤ F.total := sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (F.enough i) (F.v_nonneg i)
  have he : ∑ i ∈ univ \ F.roots, F.v (F.parent i) * F.v i ≤ F.total :=
    le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (F.enough i)
      (F.v_nonneg (F.parent i))) F.parent_sum
  linarith [F.total_bound hd]

include F in
theorem call_count (hd : 0 ≤ d) : (Fintype.card ι : ℝ) ≤ 12*d^2 := by
  apply le_trans _ (F.total_bound hd)
  calc
    _ = ∑ _i : ι, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => one_le_mul_of_one_le_of_one_le
      (F.lower i) ((F.lower i).trans (F.enough i))
end Forest
end QIso.Budget
