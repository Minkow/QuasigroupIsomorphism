import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Normalized finite sums. The domain of a mean is always specified by its integrand. -/

namespace QIso.Fourier
open Finset
open scoped ComplexConjugate
noncomputable section

variable {A B K : Type*} [Fintype A] [Fintype B] [Field K]

def mean (f : A → K) : K := (∑ a, f a) / Fintype.card A

theorem mean_congr {f g : A → K} (h : ∀ a, f a = g a) : mean f = mean g :=
  congrArg mean (funext h)

theorem mean_equiv (e : A ≃ B) (f : A → K) (g : B → K) (h : ∀ a, f a = g (e a)) :
    mean f = mean g := by
  rw [mean, mean, Fintype.card_congr e, Fintype.sum_equiv e f g h]

theorem mean_comp (e : A ≃ B) (f : B → K) : mean (fun a => f (e a)) = mean f :=
  mean_equiv e _ _ (fun _ => rfl)

theorem mean_comm (f : A → B → K) :
    mean (fun a => mean (f a)) = mean (fun b => mean fun a => f a b) := by
  simp only [mean, ← sum_div]
  rw [sum_comm, div_right_comm]

@[simp] theorem mean_const [Nonempty A] [CharZero K] (c : K) :
    mean (fun _ : A => c) = c := by
  have h : (Fintype.card A : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

theorem mean_left (c : K) (f : A → K) : mean (fun a => c * f a) = c * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem mean_right (f : A → K) (c : K) : mean (fun a => f a * c) = mean f * c := by
  simp only [mean, ← sum_mul, div_mul_eq_mul_div]

theorem mean_add (f g : A → K) : mean (fun a => f a + g a) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_sub (f g : A → K) : mean (fun a => f a - g a) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_sum (f : A → B → K) :
    mean (fun a => ∑ b, f a b) = ∑ b, mean fun a => f a b := by
  simp only [mean, ← sum_div, sum_comm (s := (univ : Finset A)) (t := (univ : Finset B))]

theorem mean_conj (f : A → ℂ) : mean (fun a => conj (f a)) = conj (mean f) := by
  simp [mean]

theorem coe_mean (f : A → ℝ) : Complex.ofReal (mean f) = mean fun a : A => (f a : ℂ) := by
  simp [mean]

theorem mean_le {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (by positivity)

theorem mean_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg (fun a _ => h a)) (by positivity)

theorem mean_bound [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) :
    mean f ≤ c := (mean_le h).trans_eq (mean_const (A := A) c)

theorem mean_sq (f : A → ℝ) [Nonempty A] :
    mean f ^ 2 ≤ mean fun a => f a ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have hp : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean
  rw [div_pow]
  field_simp
  nlinarith

theorem norm_mean_le (f : A → ℂ) : ‖mean f‖ ≤ mean fun a => ‖f a‖ := by
  rw [mean, norm_div, Complex.norm_natCast, mean]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem norm_mean_bound [Nonempty A] {f : A → ℂ} {c : ℝ} (h : ∀ a, ‖f a‖ ≤ c) :
    ‖mean f‖ ≤ c := (norm_mean_le _).trans (mean_bound h)

theorem mean_CS [Nonempty A] (f : A → ℂ) :
    ‖mean f‖ ^ 2 ≤ mean fun a => ‖f a‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_mean_le f) 2).trans (mean_sq _)

theorem mean_CS_mul [Nonempty A] {f : A → ℂ} (hf : ∀ a, ‖f a‖ ≤ 1) (g : A → ℂ) :
    ‖mean (fun a => f a * g a)‖ ^ 2 ≤ mean fun a => ‖g a‖ ^ 2 := by
  refine (mean_CS _).trans (mean_le fun a => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf _)

theorem unit_mul {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

theorem ofNormSq (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = x * conj x := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem cancel_unit {x : ℂ} (hx : ‖x‖ = 1) : x * conj x = 1 := by
  rw [← ofNormSq, hx]
  norm_num

theorem mean_square (f : A → ℂ) :
    ((‖mean f‖ ^ 2 : ℝ) : ℂ) =
      mean (fun x => mean (fun y => f x * conj (f y))) := by
  simp only [ofNormSq, mean_left, mean_conj, mean_right]

theorem coe_norm {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

end
end QIso.Fourier
