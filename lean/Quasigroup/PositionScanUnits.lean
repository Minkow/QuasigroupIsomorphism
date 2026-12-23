import Quasigroup.PositionScanTotal

/-! One integer exponent for the branch count estimates. Its ceiling is taken only after evaluating the common real power. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open PrimeCuts
universe u
variable {d z L B c W x t h n : ℕ}
set_option maxHeartbeats 830000

def units (x : ℕ) : ℕ := ⌈(x:ℝ)^((2:ℝ)-FlagRun.σ)⌉₊

theorem linear (p : 0 < x) : x ≤ units x := by
  have u : (1:ℝ) ≤ x := by exact_mod_cast p
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le u
    (show (1:ℝ) ≤ 2-FlagRun.σ by norm_num [FlagRun.σ])

theorem small_product (p : 0 < x) : FlagRun.size x * x ≤ 2*units x := by
  have u : (1:ℝ) ≤ x := by exact_mod_cast p
  have y : (1:ℝ) ≤ (x:ℝ)^FlagRun.σ :=
    Real.one_le_rpow u (by norm_num [FlagRun.σ])
  have a : (FlagRun.size x:ℝ) ≤ 2*(x:ℝ)^FlagRun.σ := by
    have j := Nat.ceil_lt_add_one (show 0 ≤ (x:ℝ)^FlagRun.σ by positivity)
    unfold FlagRun.size
    linarith
  have b : (x:ℝ)^FlagRun.σ * (x:ℝ) ≤ (units x:ℝ) := by
    rw [←Real.rpow_add_one (by positivity : (x:ℝ) ≠ 0)]
    exact (Real.rpow_le_rpow_of_exponent_le u
      (show FlagRun.σ+1 ≤ 2-FlagRun.σ by norm_num [FlagRun.σ])).trans (Nat.le_ceil _)
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  exact (mul_le_mul_of_nonneg_right a (by positivity)).trans (by rw [mul_assoc]; gcongr)

theorem rate_bound (p : 0 < x) : rate x ≤ 2^(25*units x) := by
  have a : 0 < units x := p.trans_le (linear p)
  have b : ⌊(2:ℝ)^(24*(x:ℝ)^((2:ℝ)-FlagRun.σ))⌋₊ ≤ 2^(24*units x) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [Nat.cast_pow,← Real.rpow_natCast]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  refine le_trans (b := 2^(24*units x+1)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ,rate]
  have e : 0 < 2^(24*units x) := by positivity
  omega

end QIso.PositionScan

