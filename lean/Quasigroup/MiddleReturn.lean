import Quasigroup.MiddleFraction

/-! All numerical hypotheses of the return induction follow uniformly for the same cutoff and restart factor K. No rank test on the small summand fibers is needed. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast
variable {η ζ : ℝ} {M : ℝ}
namespace Width
variable {X : Type u} (A : Finset X)
  (h : Width W g)
include h

theorem return_price (v : s ≤ W) :
    4*(((2^g:ℕ):ℝ)^s)^2 * dyadic (level W g 4) <
      Returns.decay (dyadic g) s * dyadic (level W g 2) := by
  rw [two_cost,factor,← combine]
  exact strict le_rfl (by have := h.energy_loss v; omega)

theorem return_loss (v : s ≤ W) :
    4*((s:ℝ)*((2^g:ℕ):ℝ)^s*dyadic (level W g 2)) ≤ Returns.decay (dyadic g) s := by
  rw [factor,← mul_assoc]
  apply pay _ (h.freq_loss v)
  have y : (s:ℝ) ≤ 2^s := by exact_mod_cast (Nat.lt_two_pow_self.le : s ≤ 2^s)
  push_cast
  rw [pow_add,pow_add,pow_mul 2 g s,show (2:ℝ)^(2:ℕ) = 4 by norm_num,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y (by norm_num)) (by positivity)

theorem return_budget (v : s ≤ W) (n : (2:ℝ)^(level W g 15) ≤ Energy.num A) :
    Returns.Budget A (2^g) ((2^g:ℕ):ℝ) (dyadic g) (dyadic (level W g 2))
      (dyadic (level W g 4)) s := by
  refine ⟨unit h.positive,?_,dyadic_pos _,le_one _,dyadic_pos _,(dyadic_pos _).le,?_,
    factor_size h.high n,h.return_price v,h.return_loss v⟩
  · exact_mod_cast (unit h.positive).le
  push_cast
  have y := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (h.lower v)).trans n
  rwa [pow_add,pow_one,pow_mul] at y

theorem cover_cost (v : s ≤ W) : (2:ℝ)^level W g 6*2*((2^g:ℕ):ℝ)^s ≤ 2^shifts W g := by
  have y := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (h.translation v)
  push_cast
  rwa [pow_add,pow_succ,pow_mul] at y

end Width

end QIso.Middle

