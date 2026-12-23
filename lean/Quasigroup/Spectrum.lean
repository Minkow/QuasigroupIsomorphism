import Quasigroup.Mean
import Mathlib.Tactic.LinearCombination

/-! Difference spectra with the normalization in the color-prediction argument. -/
namespace QIso.Fourier
open Finset
open scoped ComplexConjugate
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

abbrev Dual (G : Type*) [AddCommGroup G] := AddChar G ℂ
abbrev Form (G : Type*) [AddCommGroup G] := G →+ Dual G

theorem char_neg (χ : Dual G) (x : G) : χ (-x) = conj (χ x) := by
  have h := cancel_unit (χ.norm_apply x)
  rw [χ.map_neg_eq_inv]
  exact inv_eq_of_mul_eq_one_right h

theorem char_sub (χ : Dual G) (x y : G) : χ (x - y) = χ x * conj (χ y) := by
  rw [sub_eq_add_neg, χ.map_add_eq_mul, char_neg]

theorem sub_char (χ ψ : Dual G) (x : G) : (χ - ψ) x = χ x * conj (ψ x) := by
  rw [AddChar.sub_apply, char_neg]

def hat (f : G → ℂ) (χ : Dual G) : ℂ := mean fun x => f x * conj (χ x)
def diff (f : G → ℂ) (h x : G) : ℂ := f (x+h) * conj (f x)
def corr (f : G → ℂ) (h : G) : ℂ := mean (diff f h)
def energy (f : G → ℂ) : ℝ := mean fun x => ‖f x‖ ^ 2
def fourth (f : G → ℂ) : ℝ := ∑ χ, ‖hat f χ‖ ^ 4
def beta (f : G → ℂ) (B : Form G) : ℝ := mean fun h => ‖hat (diff f h) (B h)‖ ^ 2
def Small (f : G → ℂ) : Prop := ∀ x, ‖f x‖ ≤ 1

omit [Fintype G] in
theorem Small.diff_bound {f : G → ℂ} (hf : Small f) (h : G) : Small (diff f h) := by
  intro x
  exact unit_mul (hf _) (by rw [Complex.norm_conj]; exact hf _)

theorem Small.hat_bound {f : G → ℂ} (hf : Small f) (χ : Dual G) : ‖hat f χ‖ ≤ 1 := by
  refine norm_mean_bound fun x => ?_
  simp [χ.norm_apply, hf x]

theorem Small.energy_bound {f : G → ℂ} (hf : Small f) : energy f ≤ 1 := by
  refine mean_bound fun x => ?_
  simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2

theorem inversion (f : G → ℂ) (x : G) :
    (∑ χ : Dual G, hat f χ * χ x) = f x := by
  classical
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = mean (fun y => ∑ χ : Dual G, f y * χ (x-y)) := by
      rw [mean_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [hat, ← mean_right]
      exact mean_congr fun y => by rw [char_sub]; ring
    _ = f x := by
      simp only [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
      rw [mean, sum_ite_eq, if_pos (mem_univ x), mul_div_cancel_right₀ _ hn]

theorem parseval (f : G → ℂ) : (∑ χ, ‖hat f χ‖ ^ 2) = energy f := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, energy, coe_mean]
  simp only [ofNormSq]
  calc
    _ = mean (fun x => ∑ χ : Dual G, (hat f χ * χ x) * conj (f x)) := by
      rw [mean_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [show conj (hat f χ) = mean (fun x => conj (f x * conj (χ x))) from
        (mean_conj _).symm, ← mean_left]
      exact mean_congr fun x => by rw [map_mul, starRingEnd_self_apply]; ring
    _ = _ := mean_congr fun x => by rw [← sum_mul, inversion]

theorem transform_corr (f : G → ℂ) (χ : Dual G) :
    hat (corr f) χ = ((‖hat f χ‖ ^ 2 : ℝ) : ℂ) := by
  unfold hat corr diff
  simp only [← mean_right, mean_square]
  rw [mean_comm (fun h x => f (x + h) * conj (f x) * conj (χ h)),
      mean_comm (fun x y => f x * conj (χ x) * conj (f y * conj (χ y)))]
  refine mean_congr fun x => mean_equiv (Equiv.addLeft x) _ _ fun h => ?_
  simp only [Equiv.coe_addLeft, AddChar.map_add_eq_mul, map_mul, starRingEnd_self_apply]
  have e := cancel_unit (χ.norm_apply x)
  linear_combination - f (x + h) * conj (f x) * conj (χ h) * e

theorem fourth_eq (f : G → ℂ) : fourth f = energy (corr f) := by
  rw [← parseval]
  refine sum_congr rfl fun χ _ => ?_
  rw [transform_corr, coe_norm (sq_nonneg _)]
  ring

theorem fourth_bound {f : G → ℂ} (hf : Small f) {r : ℝ}
    (h : ∀ χ, ‖hat f χ‖ ≤ r) : fourth f ≤ r ^ 2 := by
  calc
    _ ≤ ∑ χ, r ^ 2 * ‖hat f χ‖ ^ 2 := by
      refine sum_le_sum fun χ _ => ?_
      rw [show ‖hat f χ‖ ^ 4 = ‖hat f χ‖ ^ 2 * ‖hat f χ‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h χ) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, parseval]
      exact mul_le_of_le_one_right (sq_nonneg _) hf.energy_bound

end
end QIso.Fourier
