import Quasigroup.ForecastScale

/-! The cost of telescoping a box and the allowed arity of its color observation, with the actual floor for the box side. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}

theorem volume_limit :
    ∀ᶠ d : ℕ in atTop, (single d+1)*sideLen d^3 ≤ cube d ∧
      3*sideLen d^2 ≤ limitArity d := by
  filter_upwards [eventually_ge_atTop 1,
    Cluster.Paper.limit (by norm_num : (0.005:ℝ) < 0.006) 3,
    Cluster.Paper.limit (by norm_num : (0.002:ℝ) < 0.02) 3] with d hd u v
  have z : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have p : 0 < (d:ℝ) := by linarith
  have a : (single d:ℝ)+1 ≤ 3*(d:ℝ)^(0.002:ℝ) := by
    unfold single
    linarith [Real.one_le_rpow z (by norm_num : (0:ℝ) ≤ 0.002),
      Nat.ceil_lt_add_one (show 0 ≤ (d:ℝ)^(0.002:ℝ) by positivity)]
  have t : (sideLen d:ℝ) ≤ (d:ℝ)^(0.001:ℝ) := Nat.floor_le (by positivity)
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul a (pow_le_pow_left₀ (by positivity) t 3) (by positivity)
      (by positivity)).trans (le_trans ?_ (Nat.le_ceil _))
    rw [mul_assoc,← Real.rpow_mul_natCast p.le,← Real.rpow_add p]
    norm_num at u ⊢
    exact u.le
  apply Nat.le_floor
  push_cast
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t 2)
    (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [← Real.rpow_mul_natCast p.le]
  norm_num at v ⊢
  exact v.le

theorem prefix_estimate (t : 2 ≤ T) :
    30000*T^5 ≤ prefixBits T ∧ T ≤ prefixBits T ∧ T^3*(2*T) ≤ prefixBits T := by
  have w : 0 < T := by omega
  have z := Nat.pow_le_pow_right w (by decide : 5 ≤ 20)
  have a := Nat.pow_le_pow_right w (by decide : 4 ≤ 20)
  have b := Nat.le_self_pow (by decide : 20 ≠ 0) T
  rw [prefixBits,mul_pow,show T^3*(2*T)=2*T^4 by ring]
  omega

end QIso.Forecast

