import Quasigroup.ForecastLengths

/-! A single failing slot and test are fixed on the source. Pay for every persistent prefix of the target, without summing over all possible choices of the failing slot. -/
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

def unitCost (d : ℕ) (η : ℝ) := (2:ℝ)^(η*d)
def pointCap (d : ℕ) (η : ℝ) := (2:ℝ)^rankCut d * (2:ℝ)^(η*d/2)

include h
theorem point_budget :
    (2:ℝ)^prefixBits T*pointCap d η < unitCost d η := by
  have y := h.fits.room
  have a : 2*rankCut d ≤ T*rankCut d := Nat.mul_le_mul_right _ h.window.types
  have v := (Nat.cast_le (α := ℝ)).mpr a
  unfold extra at y
  push_cast at v y
  rw [pointCap,unitCost,← Real.rpow_natCast,← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

theorem density_price (v : m ≤ 2^densityBits d) : (m:ℝ) ≤ pointCap d η := by
  apply le_trans (b := (2:ℝ)^rankCut d)
  · have z := h.twice
    exact_mod_cast v.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show densityBits d ≤ rankCut d by omega))
  have j : 0 ≤ η*d := (Nat.cast_nonneg _).trans h.fits.room.le
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by norm_num) (by linarith))

theorem defect_price {p : ℕ} (base : p ≤ 2^T) :
    badCap p T d ≤ 2^rankCut d := by
  have v : 0 < 2^((2*T)^5)*T := Nat.mul_pos (by positivity)
    (lt_of_lt_of_le (by decide : 0 < 2) h.window.types)
  unfold badCap
  calc
    _ ≤ 2^((2*T)^5)*T * p^width T * (centerBound p T d)^4 :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ v)
    _ ≤ 2^listCost T d := (small_union base).le
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h.lists

end QIso.Forecast

