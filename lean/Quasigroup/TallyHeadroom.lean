import Quasigroup.TallyGrowth

/-! Even with an extra n raised to the sixth power of z per event, the local multiplicity is at most n to twice the twelfth power of z. The latter costs at most d squared over z squared bits. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Follow.Tally
open Geometry.ZScale Agenda
variable {n z : ℕ} (j : Ready n z)
include j

theorem exponent_sum : coeff*z^3+2+z^6+z^12+13+z^6 ≤ 2*z^12 := by
  have big : coeff+17 ≤ z := (show coeff+17 ≤ 10^36 by decide).trans j.largeZ
  have a : 1 ≤ z^6 := one_le_pow₀ j.largeZ.pos
  have i := Nat.mul_le_mul_left coeff (Nat.pow_le_pow_right j.largeZ.pos (by decide : 3 ≤ 6))
  have u : (coeff+17)*z^6 ≤ z^12 := by
    apply (Nat.mul_le_mul_right _ big).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right j.largeZ.pos (by decide)
  rw [add_mul] at u
  omega

theorem multiplicity : allowance n z*n^(z^6) ≤ n^(2*z^12) := by
  apply (Nat.mul_le_mul_right _ (allowance_small j)).trans
  rw [cap,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (Nat.le_trans (by decide) j.lowerN) (exponent_sum j)

theorem leading : (n:ℝ)^(2*z^12) ≤ (2:ℝ)^((Real.logb 2 n)^2/(z:ℝ)^2) := by
  have p : 0 < (z:ℝ) := by exact_mod_cast j.largeZ.pos
  have a : 2 ≤ (z:ℝ) := by exact_mod_cast (show 2 ≤ 10^36 by decide).trans j.largeZ
  have d := Entropy.Window.lg_ge j.lowerN
  have u : ((2*z^12:ℕ):ℝ)*(z:ℝ)^2 ≤ Real.logb 2 n := by
    push_cast
    apply le_trans _ j.fit
    rw [mul_assoc,← pow_add]
    exact (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (z:ℝ)^(12+2))).trans_eq
      (by rw [← pow_succ'])
  have v : Real.logb 2 n*((2*z^12:ℕ):ℝ) ≤ (Real.logb 2 n)^2/(z:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),mul_assoc,pow_two (Real.logb 2 n)]
    exact mul_le_mul_of_nonneg_left u (by linarith)
  have m : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) j.lowerN)
  have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) v
  rwa [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb (by norm_num) (by norm_num) m,
    Real.rpow_natCast] at e

end QIso.Follow.Tally

