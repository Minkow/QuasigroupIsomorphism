import Quasigroup.SourcePlanSpread

/-! Use the eighth power of the former local estimate. Even with the additional source scans the original exponent coefficient suffices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Agenda Geometry.Stage Geometry.ZScale
variable {α : Type u} [Fintype α] {P : Table α}
  {H : Stage P} {s : Stack.Scale} {n z : ℕ} {p : Page H}
  {C D : Config P} {k : ℕ}
variable {K : Stage P} {L : List (Page H)}

open Follow
variable (j : Ready n z)
include j

theorem reserve : (spread n z:ℝ) ≤ (2:ℝ)^((coeff:ℝ)*(Real.logb 2 n)^2/(z:ℝ)) := by
  have p : 1 ≤ (z:ℝ) := by exact_mod_cast j.largeZ.pos
  have c : 8 ≤ (coeff:ℝ) := by norm_num [coeff]
  have h : ((n:ℝ)^(2*z^12))^8 = (n:ℝ)^(16*z^12) := by
    rw [← pow_mul,show 2*z^12*8 = 16*z^12 by omega]
  refine le_trans (by exact_mod_cast spread_le j : (spread n z:ℝ) ≤ (n:ℝ)^(16*z^12)) ?_
  rw [← h]
  refine (pow_le_pow_left₀ (by positivity) (Tally.leading j) 8).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  rw [div_mul_eq_mul_div,mul_comm ((Real.logb 2 n)^2)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right c (by positivity))
    (by linarith) (by nlinarith)

end QIso.SourcePlan

