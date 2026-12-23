import Quasigroup.InterpolateCertified
import Quasigroup.Uniform

/-! Fix the paper's dyadic threshold. The log sizes of the two groups may grow up to d times the number of types. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
open Filter
namespace Paper

def dim (d : ℝ) := ⌈d^(1.000001:ℝ)⌉₊+1
def scale (d : ℝ) := ⌊d^(0.04:ℝ)⌋₊
def reciprocal (d : ℝ) : ℕ := 2^scale d

theorem positive (d : ℝ) : 1 ≤ dim d := Nat.succ_pos _

theorem dim_bound {d : ℝ} (h : 1 ≤ d) : (dim d : ℝ) ≤ 3*d^(1.000001:ℝ) := by
  have e := Real.one_le_rpow h (show 0 ≤ (1.000001:ℝ) by norm_num)
  unfold dim
  push_cast
  linarith [Nat.ceil_lt_add_one (show 0 ≤ d^(1.000001:ℝ) by linarith)]

theorem sufficient (d : ℝ) {m : ℕ} (hm : 0 < m)
    (h : (m:ℝ) ≤ 2^(d^(1.000001:ℝ))) : bits m ≤ dim d := by
  have t : d^(1.000001:ℝ) < (dim d : ℝ) := by
    unfold dim
    push_cast
    linarith [Nat.le_ceil (d^(1.000001:ℝ))]
  have u := h.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) t)
  rw [Real.rpow_natCast] at u
  apply Nat.succ_le_of_lt
  rw [Nat.log2_lt hm.ne']
  exact_mod_cast u

theorem scale_bound : ∀ᶠ d : ℝ in atTop, dim d ≤ 2^scale d := by
  have r := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).eventually
    (Budget.bits_dominated (by norm_num : (0:ℝ) < 0.02))
  filter_upwards [r,(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.999999)).eventually
    (eventually_ge_atTop 3),eventually_ge_atTop 1] with d bitsBound slack hd
  have pos : 0 < d := by linarith
  have h : (dim d : ℝ) ≤ d^2 := calc
    _ ≤ 3*d^(1.000001:ℝ) := dim_bound hd
    _ ≤ d^(0.999999:ℝ)*d^(1.000001:ℝ) := mul_le_mul_of_nonneg_right slack (by positivity)
    _ = _ := by rw [← Real.rpow_add pos]; norm_num
  have y : 1+Real.logb 2 (d^2) ≤ d^(0.04:ℝ) := by
    change 1+Real.logb 2 (d^2) ≤ (d^2)^(0.02:ℝ) at bitsBound
    rw [← Real.rpow_natCast_mul pos.le] at bitsBound
    norm_num at bitsBound ⊢
    exact bitsBound
  have e : Real.logb 2 (d^2) ≤ (scale d : ℝ) := by
    unfold scale
    linarith [Nat.lt_floor_add_one (d^(0.04:ℝ))]
  have t := h.trans ((Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp e)
  rw [Real.rpow_natCast] at t
  exact_mod_cast t

end Paper
end QIso.Interpolate

