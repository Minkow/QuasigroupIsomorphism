import Quasigroup.PrimeCutsWindow
import Quasigroup.ZDensity
import Quasigroup.StackExponent

/-! Use the same floor as the table search. Constants and degrees of all cost envelopes are chosen before the reciprocal exponent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {d z L A H c t W : ℕ}
set_option maxHeartbeats 460000
open Filter
variable {ε : ℝ} {n K C : ℕ}

abbrev tableZ := Geometry.ZScale.exponent

def envelope (K C z d : ℕ) := K*z^C*costLog d^C

theorem dimensions_tend : Tendsto costLog atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2^b)] with n h
  have hn : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) h
  exact ((Nat.le_log2 hn.ne').mpr h).trans (Nat.le_succ _)

theorem integer_scale (hn : 0 < n) (ep : 0 < ε) :
    tableZ n ε ≤ ⌊(costLog n:ℝ)^ε⌋₊ := by
  have h := Stack.bits hn
  have t : Real.logb 2 n ≤ (costLog n:ℝ) := by simpa [costLog] using h
  exact Nat.floor_mono (Real.rpow_le_rpow
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn : (1:ℝ) ≤ n)) t ep.le)

theorem dominates (K C : ℕ) (ep : 0 < ε)
    (small : ε < 2*τ/(4*((C:ℝ)+1))) :
    ∀ᶠ n : ℕ in atTop,
      envelope K C (tableZ n ε) (costLog n) ≤ capAt (costLog n) := by
  have b := (tendsto_natCast_atTop_atTop (R := ℝ)).comp dimensions_tend
  filter_upwards [b.eventually (Budget.uniform C (K:ℝ) ep small),
    eventually_ge_atTop 1] with n h hn
  let d := costLog n
  change (K:ℝ)*(⌊(d:ℝ)^ε⌋₊:ℝ)^C*(1+Real.logb 2 d)^C ≤ (d:ℝ)^(2*τ/2) at h
  rw [show 2*τ/2 = τ by ring] at h
  apply Nat.le_floor
  unfold envelope
  push_cast
  have t := Nat.cast_le (α := ℝ) |>.mpr (integer_scale hn ep)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t C)
      (Nat.cast_nonneg K))
    (pow_le_pow_left₀ (by positivity) (cost_upper (Nat.succ_pos n.log2)) C)
    (by positivity) (by positivity)).trans h

end QIso.PrimeCuts

