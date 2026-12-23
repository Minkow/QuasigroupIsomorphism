import Quasigroup.Entropy
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.GCongr

/-!
# Counting, real entropy and exact comparisons (§6)

Each occupied class of size m occurs m times in the product below.
Comparing two scores requires only natural-number arithmetic after the
labels are known.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace QIso.Entropy
universe u v
variable {Ω : Type u} [Fintype Ω]

def uniform (_ : Ω) : ℝ := 1 / (Fintype.card Ω : ℝ)
def block (A : Setoid Ω) (x : Ω) : Finset Ω := univ.filter (A.r x)
def count (A : Setoid Ω) (x : Ω) := (block A x).card
def mean (A : Setoid Ω) : ℝ :=
  (∑ x, Real.logb 2 (count A x)) / (Fintype.card Ω : ℝ)
def gain (A : Setoid Ω) (m : ℕ) := Real.logb 2 m - mean A
def score (A : Setoid Ω) (m : ℕ) :=
  2*H uniform A + Real.logb 2 m - Real.logb 2 (Fintype.card Ω)

theorem count_pos (A : Setoid Ω) (x : Ω) : 0 < count A x :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, A.iseqv.refl _⟩⟩

theorem uniform_mass (A : Setoid Ω) (x : Ω) :
    mass uniform A x = (count A x : ℝ) / Fintype.card Ω := by
  rw [mass, ← sum_filter]
  unfold uniform
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  rfl

variable [Nonempty Ω]
theorem uniform_positive (x : Ω) : 0 < uniform x := by unfold uniform; positivity

theorem uniform_entropy (A : Setoid Ω) :
    H uniform A = Real.logb 2 (Fintype.card Ω) - mean A := by
  have nn : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  have hcount (x : Ω) : (count A x : ℝ) ≠ 0 := (Nat.cast_pos.mpr (count_pos A x)).ne'
  unfold H
  simp_rw [uniform_mass, Real.log_div (hcount _) nn]
  unfold uniform mean Real.logb
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div]
  field_simp
  ring

theorem score_split (A : Setoid Ω) (m : ℕ) :
    score A m = H uniform A + gain A m := by
  rw [score, uniform_entropy, gain]
  ring

theorem mean_bound (A : Setoid Ω) {m : ℕ} (cap : ∀ x, count A x ≤ m) :
    mean A ≤ Real.logb 2 m := by
  apply (div_le_iff₀ (show 0 < (Fintype.card Ω : ℝ) by positivity)).mpr
  calc
    _ ≤ ∑ _x : Ω, Real.logb 2 m := by
      exact sum_le_sum fun x _ => Real.logb_le_logb_of_le (by norm_num)
        (Nat.cast_pos.mpr (count_pos A x)) (by exact_mod_cast cap x)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem entropy_nonneg (A : Setoid Ω) : 0 ≤ H uniform A := by
  rw [uniform_entropy]
  exact sub_nonneg.mpr (mean_bound A (fun x => card_le_univ (block A x)))

theorem score_bounds (A : Setoid Ω) {m : ℕ} (cap : ∀ x, count A x ≤ m) :
    H uniform A ≤ score A m ∧ gain A m ≤ score A m ∧
      |Real.logb 2 m - Real.logb 2 (Fintype.card Ω)| ≤ score A m := by
  have hh := entropy_nonneg A
  rw [uniform_entropy] at hh
  rw [score_split, uniform_entropy, gain, abs_le]
  have he := mean_bound A cap
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem large_block (A : Setoid Ω) (m : ℕ) (hm : 0 < m) :
    ∃ x, (∀ y, count A y ≤ count A x) ∧
      (m : ℝ) ≤ 2^(gain A m) * count A x ∧
      (Fintype.card Ω : ℝ) ≤ 2^(H uniform A) * count A x := by
  obtain ⟨x, _, hx⟩ := exists_max_image univ (count A) univ_nonempty
  have top : ∀ y, count A y ≤ count A x := fun y => hx y (mem_univ _)
  have e := mean_bound A top
  have hc : (0 : ℝ) < count A x := Nat.cast_pos.mpr (count_pos A x)
  have aux (n : ℕ) (hn : 0 < n) :
      (n : ℝ) ≤ 2^(Real.logb 2 n - mean A) * count A x := by
    have hn' : (0 : ℝ) < n := by positivity
    rw [← div_le_iff₀ hc, ← Real.logb_le_iff_le_rpow (by norm_num) (div_pos hn' hc),
      Real.logb_div hn'.ne' hc.ne']
    linarith
  exact ⟨x, top, aux m hm, by rw [uniform_entropy]; exact aux _ Fintype.card_pos⟩

omit [Nonempty Ω] in
/-- Distinct occupied classes give disjoint translates of a largest
fiber. The assumptions are exactly cancellation and separation of the
chosen representatives, so this also works for short sums. -/
theorem disjoint_translates {Δ : Type v} [Fintype Δ]
    (A : Setoid Ω) (S : Finset Ω) (d : Ω → Ω → Δ)
    (separate : ∀ x ∈ S, ∀ y ∈ S, A.r x y → x = y)
    (cancel : ∀ x y u v, d x u = d y v → A.r u v → A.r x y)
    (inj : ∀ x, Function.Injective (d x)) (z : Ω) :
    S.card * count A z ≤ Fintype.card Δ := by
  let F : ↥S × ↥(block A z) → Δ := fun p => d p.1.val p.2.val
  have hf : Function.Injective F := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    change d x.val a.val = d y.val b.val at h
    have ha : A.r z a.val := (mem_filter.mp a.property).2
    have hb : A.r z b.val := (mem_filter.mp b.property).2
    have e : x = y := Subtype.ext (separate _ x.property _ y.property
      (cancel _ _ _ _ h (A.iseqv.trans (A.iseqv.symm ha) hb)))
    subst y
    exact Prod.ext rfl (Subtype.ext (inj x.val h))
  simpa [Fintype.card_prod, count] using Fintype.card_le_of_injective F hf

/-- The denominator is the product over occupied blocks of m^(2m). -/
def denom (A : Setoid Ω) : ℕ := ∏ x, (count A x)^2

omit [Nonempty Ω] in
theorem denom_pos (A : Setoid Ω) : 0 < denom A :=
  prod_pos fun x _ => pow_pos (count_pos A x) _

theorem integer_score (A : Setoid Ω) (m : ℕ) :
    (Fintype.card Ω : ℝ) * (score A m - Real.logb 2 (Fintype.card Ω)) =
      Real.logb 2 ((m^(Fintype.card Ω) : ℕ) : ℝ) - Real.logb 2 (denom A) := by
  have eq : Real.logb 2 (denom A) = 2 * ∑ x, Real.logb 2 (count A x) := by
    unfold denom
    rw [Nat.cast_prod, Real.logb_prod _ _ (fun x _ =>
      (Nat.cast_pos.mpr (pow_pos (count_pos A x) _)).ne'), mul_sum]
    apply sum_congr rfl
    intro x _
    rw [Nat.cast_pow, Real.logb_pow]
    norm_num
  rw [eq, Nat.cast_pow, Real.logb_pow, score, uniform_entropy, mean]
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Exact comparison, including ties. No numerical logarithms are required. -/
theorem compare (A D : Setoid Ω) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    score A m ≤ score D n ↔
    m^(Fintype.card Ω) * denom D ≤ n^(Fintype.card Ω) * denom A := by
  have hc : (0 : ℝ) < Fintype.card Ω := by positivity
  have ha := denom_pos A
  have hd := denom_pos D
  have bound :
      Real.logb 2 ((m^(Fintype.card Ω) : ℕ) : ℝ) + Real.logb 2 (denom D) ≤
      Real.logb 2 ((n^(Fintype.card Ω) : ℕ) : ℝ) + Real.logb 2 (denom A) ↔
      m^(Fintype.card Ω) * denom D ≤ n^(Fintype.card Ω) * denom A := by
    rw [← Real.logb_mul (by positivity) (by positivity),
        ← Real.logb_mul (by positivity) (by positivity),
        Real.logb_le_logb (by norm_num) (by positivity) (by positivity)]
    exact_mod_cast Iff.rfl
  rw [← bound]
  rw [← sub_le_sub_iff_right (Real.logb 2 (Fintype.card Ω)), ← mul_le_mul_iff_right₀ hc,
    integer_score A m, integer_score D n]
  constructor <;> intro h <;> linarith

end QIso.Entropy
