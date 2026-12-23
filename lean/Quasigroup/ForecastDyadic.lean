import Quasigroup.ForecastScale

/-! The same integer bit budget controls Fourier errors, telescoping loss, and the union over all digit predictions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}

theorem le_one (k : ℕ) : dyadic k ≤ 1 := by
  rw [dyadic,← one_div]
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem combine (k m : ℕ) : dyadic (k+m) = dyadic k * dyadic m := by
  rw [dyadic,dyadic,dyadic,pow_add,mul_inv]

theorem power (k m : ℕ) : dyadic (k*m) = dyadic k^m := by
  rw [dyadic,dyadic,pow_mul,inv_pow]

theorem anti (h : k ≤ m) : dyadic m ≤ dyadic k := by
  rw [dyadic,dyadic,← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem pay {x : ℝ} (c : x ≤ 2^k) (h : k+l ≤ m) :
    x*dyadic m ≤ dyadic l := by
  apply le_trans (mul_le_mul_of_nonneg_right c (dyadic_pos _).le)
  apply le_trans (mul_le_mul_of_nonneg_left (anti h) (by positivity : (0:ℝ) ≤ 2^k))
  rw [combine,← mul_assoc,dyadic,mul_inv_cancel₀ (by positivity),one_mul]

theorem scale_nat (c : N ≤ 2^k) (h : k+l ≤ m) :
    N*dyadic m ≤ dyadic l :=
  pay (by exact_mod_cast c : (N:ℝ) ≤ 2^k) h

theorem telescope (h : (q+1)*m^3 ≤ e) :
    (m:ℝ)^3*dyadic e ≤ dyadic q^(m^3) := by
  rw [← power,← Nat.cast_pow]
  exact scale_nat (Nat.lt_two_pow_self.le : m^3 ≤ 2^(m^3))
    (by rw [add_mul,one_mul,add_comm] at h; exact h)

end QIso.Forecast

