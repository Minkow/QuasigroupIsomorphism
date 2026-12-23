import Quasigroup.AxisLiftReserve

/-! Reserve one copy for the kernel calculation in addition to all auxiliary lift queries. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
variable (a : Axis.{u})
set_option maxHeartbeats 2500000
open KnownBoard
variable (l : List Axis.{u})

variable (w : Room n c ε)
include w

theorem invoice :
    (((6*costLog n^2 : ℕ):ℝ)+1) * fee n c ε +
      (1 + (2:ℝ)^KnownBoard.exponent n ε * (1+fee n c ε)) ≤ cost n c ε := by
  have u := exponent_ge w.toWindow
  have m : 1 ≤ (2:ℝ)^KnownBoard.exponent n ε := Real.one_le_rpow (by norm_num) (by linarith)
  have h : 1 ≤ fee n c ε := Real.one_le_rpow (by norm_num)
    (mul_nonneg (coeff_nn _) (by linarith))
  have step : 1 ≤ (2:ℝ)^KnownBoard.exponent n ε * fee n c ε := one_le_mul_of_one_le_of_one_le m h
  have v := mul_le_mul_of_nonneg_right (reserve_plus w) (zero_le_one.trans h)
  calc
    _ ≤ 4 * ((2:ℝ)^KnownBoard.exponent n ε * fee n c ε) := by nlinarith
    _ = (2:ℝ)^(2 + KnownBoard.exponent n ε +
        ShearBill.coefficient 2 c * KnownBoard.exponent n ε) := by
      rw [fee,Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_two]
      ring
    _ ≤ cost n c ε := by
      unfold cost KnownBoard.coefficient
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith

end QIso.AxisLift

