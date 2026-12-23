import Quasigroup.NormalGatePolynomial
import Quasigroup.AxisLiftReserve

/-! One numerical envelope for the six inputs. The degree and the base length are controlled separately from the index and from the order of the joint group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NormalGate
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open KnownBoard
set_option maxHeartbeats 2500000
variable (w : Room n c ε)

def width (n : ℕ) (ε : ℝ) := ⌊(2:ℝ)^(2*KnownBoard.exponent n ε)⌋₊

include w

theorem absorb {r : ℕ} (h : (r:ℝ) ≤ (2:ℝ)^KnownBoard.exponent n ε) :
    r ≤ width n ε :=
  Nat.le_floor (h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith [exponent_ge w.toWindow])))

theorem capacity : 2^(6*costLog n) ≤ width n ε := by
  apply Nat.le_floor
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have k := cost_upper (show 0 < n by have := w.big; omega)
  linarith [AxisLift.growth w,Entropy.Window.lg_ge w.big]

theorem two : 2 ≤ width n ε :=
  w.big.trans ((binary w.big).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show costLog n ≤ 6*costLog n by omega)).trans
      (capacity w)))

theorem width_fee : ((width n ε ^ 32 : ℕ) : ℝ) ≤ fee n c ε := by
  rw [Nat.cast_pow]
  have t := Nat.floor_le (by positivity : 0 ≤ (2:ℝ)^(2*KnownBoard.exponent n ε))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) t 32).trans ?_
  rw [← Real.rpow_mul_natCast,fee]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have a : 0 ≤ PositionScan.extra 2 c := by
    unfold PositionScan.extra PositionScan.coefficient
    positivity
  unfold ShearBill.coefficient
  push_cast
  nlinarith [exponent_ge w.toWindow]
  norm_num

end QIso.NormalGate

