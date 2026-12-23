import Quasigroup.KnownBoardGrowth

/-! The radical restriction has log index at most the original square divided by the square of the global floor. Both factors in the product are bounded before rounding. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Geometry Filter
variable {x y q : ℝ}

variable (large : 16 ≤ q) (fit : q^15 ≤ y) (iter : Real.logb 2 y ≤ q)
    (pos : 0 ≤ x) (mass : x ≤ q^4 * (y * Real.sqrt y))
include large fit

theorem root : 4*q^7 ≤ Real.sqrt y := by
  have p : 0 ≤ q := by linarith
  apply Real.le_sqrt_of_sq_le
  calc
    _ = 16*q^14 := by ring
    _ ≤ q*q^14 := mul_le_mul_of_nonneg_right large (by positivity)
    _ = q^15 := by ring
    _ ≤ _ := fit

include mass in
theorem square : x ≤ y^2 := by
  have p : 1 ≤ q := by linarith
  have u : 0 ≤ y := (by positivity : 0 ≤ q^15).trans fit
  have h : q^4 ≤ Real.sqrt y := (pow_le_pow_right₀ p (by decide : 4 ≤ 7)).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans (root large fit))
  refine mass.trans ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_)
  rw [mul_left_comm,←sq,Real.sq_sqrt u,sq]

include pos iter mass in
theorem log_price : 2 + Real.logb 2 (2+x) ≤ 4*q := by
  have y1 : 1 ≤ y := (one_le_pow₀ (by linarith : 1 ≤ q)).trans fit
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < 2+x) (show 2+x ≤ 2^2*y^2 by nlinarith [square large fit mass])
  rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h
  push_cast at h
  linarith

include pos iter mass in
theorem pay : surcharge x * q^2 ≤ y^2 := by
  have p : 1 ≤ q := by linarith
  have u : 0 ≤ y := (by positivity : 0 ≤ q^15).trans fit
  have s := log_price large fit iter pos mass
  calc
    _ ≤ x * (4*q) * q^2 := by unfold surcharge; gcongr
    _ ≤ q^4 * (y * Real.sqrt y) * (4*q) * q^2 := by gcongr
    _ = (4*q^7) * Real.sqrt y * y := by ring
    _ ≤ Real.sqrt y * Real.sqrt y * y := by gcongr; exact root large fit
    _ = y^2 := by rw [←sq,Real.sq_sqrt u,sq]

end QIso.KnownBoard

