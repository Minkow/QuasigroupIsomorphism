import Quasigroup.ForecastWindow
import Quasigroup.Uniform

/-! The number of types can grow more slowly than log d. Use a separate upper envelope for the entropy loss, preserving every original list and rank parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}

def allowance (d : ℕ) := ⌊(d:ℝ)^(0.000001:ℝ)⌋₊

theorem bits :
    ∀ᶠ d : ℕ in atTop, d+2 ≤ 2^allowance d := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Budget.bits_dominated (by norm_num : (0:ℝ) < 0.0000005)),
      Cluster.Paper.limit (by norm_num : (0.0000005:ℝ) < 0.000001) 2,
      eventually_ge_atTop 2] with d v h hd
  change 1+Real.logb 2 (d:ℝ) ≤ (d:ℝ)^(0.0000005:ℝ) at v
  have a : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have p : 0 < (d:ℝ) := by linarith
  have j := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ) < (d:ℝ)+2) (show (d:ℝ)+2 ≤ (d:ℝ)^2 by nlinarith)
  rw [Real.logb_pow,Nat.cast_ofNat] at j
  have k := Nat.lt_floor_add_one ((d:ℝ)^(0.000001:ℝ))
  change _ < (allowance d:ℝ)+1 at k
  have y : Real.logb 2 ((d:ℝ)+2) ≤ (allowance d:ℝ) := by linarith
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast] at y
  exact_mod_cast y

end QIso.Forecast

