import Quasigroup.ForecastPrices

/-! The same cap pays for a graph defect, a projected diagonal, a short relation or a frequent difference. Use it before taking a union over live prefixes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Score Predictor
variable {n M C : ℕ} (h : Costs T d η)

include h
theorem rank_price (v : m ≤ 2^rankCut d) : (m:ℝ) ≤ pointCap d η := by
  have j : 0 ≤ η*d := (Nat.cast_nonneg _).trans h.fits.room.le
  exact (show (m:ℝ) ≤ 2^rankCut d by exact_mod_cast v).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) (by linarith)))

theorem center_price {p : ℕ} (a : p ≤ 2^T) :
    p^width T ≤ 2^densityBits d := by
  have v : 0 < T := lt_of_lt_of_le (by decide : 0 < 2) h.window.types
  have u := (prefix_estimate h.window.types).1.trans h.window.names
  have z := (powers h.window).2.1
  have j := h.window.density
  refine (Nat.pow_le_pow_left a _).trans ?_
  rw [← pow_mul,width,show T*(16*T^4)=16*T^5 by ring]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem offset_price (a : m ≤ 2^densityBits d) (b : N ≤ 2^densityBits d) :
    (m:ℝ)*((N:ℝ)/tau d η) ≤ pointCap d η := by
  rw [tau,div_inv_eq_mul,← mul_assoc,pointCap]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have u := Nat.mul_le_mul a b
  rw [← pow_add,← two_mul] at u
  exact_mod_cast u.trans (Nat.pow_le_pow_right (by decide) h.twice)

end QIso.Forecast

