import Quasigroup.MiddleGaps

/-! Translate the return inequalities to powers of two. The capacity K is its own reciprocal density parameter. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast
variable {η ζ : ℝ} {M : ℝ}

theorem strict {x : ℝ} (c : x ≤ 2^k) (h : k+l < m) :
    x * dyadic m < dyadic l := by
  refine lt_of_le_of_lt (pay c (show k+(l+1) ≤ m by omega)) ?_
  rw [combine]
  have e : dyadic 1 < 1 := by norm_num [dyadic]
  exact mul_lt_of_lt_one_right (dyadic_pos _) e

theorem factor (g s : ℕ) :
    Returns.decay (dyadic g) s = dyadic ((g+1)*(2*s)) := by
  rw [Returns.decay,Forecast.power,combine,div_eq_mul_inv]
  simp [dyadic]

theorem unit (h : 1 ≤ g) : 1 < (2:ℕ)^g :=
  (by decide : 1 < (2:ℕ)^1).trans_le (Nat.pow_le_pow_right (by decide) h)

theorem size (h : (level W g 15:ℝ) ≤ η*d) (v : a ≤ level W g 15) :
    (2:ℝ)^a ≤ 2^(η*d) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((Nat.cast_le.mpr v).trans h)

theorem lt_size (h : (level W g 15:ℝ) ≤ η*d) (v : a < level W g 15) :
    (2:ℝ)^a < 2^(η*d) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((Nat.cast_lt.mpr v).trans_le h)

theorem factor_size (v : 1+g+k ≤ a) (y : (2:ℝ)^a ≤ M) :
    2*((2^g : ℕ):ℝ) ≤ dyadic k*M := by
  have u := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) v).trans y
  rw [pow_add,pow_add,pow_one] at u
  rw [dyadic,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  push_cast
  exact u

theorem two_cost (g s : ℕ) :
    4*(((2^g:ℕ):ℝ)^s)^2 = (2:ℝ)^(2+2*(g*s)) := by
  push_cast
  rw [pow_add,mul_comm 2 (g*s),pow_mul 2 (g*s) 2,pow_mul 2 g s]
  norm_num

end QIso.Middle

