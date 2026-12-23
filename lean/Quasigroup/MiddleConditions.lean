import Quasigroup.MiddleFits

/-! Two scalar hypotheses relate the integer schedule to the image budget. Each estimate is uniform for the allowed W. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast
variable {η ζ : ℝ} {M : ℝ}

structure Conditions (W g d : ℕ) (η : ℝ) : Prop extends Width W g where
  budget : level W g 16 ≤ d
  inverse : 1 ≤ η*W

theorem establish (h : Width W (scale W d)) (u : 1 ≤ η*W) :
    Conditions W (scale W d) d η :=
  ⟨h,by rw [level,scale,mul_comm]; exact Nat.div_mul_le_self _ _,u⟩

theorem all_cost (h : Width W (scale W d)) :
    d ≤ scale W d * restarts W := by
  have q := h.positive
  have t := (Nat.div_lt_iff_lt_mul (Nat.pow_pos h.one : 0 < W^16)).mp
    (show d/W^16 < scale W d+1 from Nat.lt_succ_self _)
  rw [restarts,← mul_assoc]
  exact t.le.trans (Nat.mul_le_mul_right _ (by omega))

namespace Conditions
variable (h : Conditions W g d η)
include h

theorem room : (level W g 15:ℝ) ≤ η*d := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr h.one)
  rw [← Nat.cast_mul,times]
  exact (Nat.cast_le.mpr h.budget).trans (by
    linarith [mul_le_mul_of_nonneg_right h.inverse (Nat.cast_nonneg (α := ℝ) d)])

theorem bottom : g ≤ d := (h.up 16).trans h.budget

theorem gap : (level W g 6:ℝ) < η*d/10 := by
  have u : 20*(level W g 6:ℝ) < (level W g 15:ℝ) := by exact_mod_cast h.margin
  linarith [h.room,Nat.cast_nonneg (α := ℝ) (level W g 6)]

theorem big : 0 < η*d := by linarith [h.gap,Nat.cast_nonneg (α := ℝ) (level W g 6)]

end Conditions

end QIso.Middle

