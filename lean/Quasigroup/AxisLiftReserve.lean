import Quasigroup.KnownBoardCharge

/-! The global comparison budget has room for one auxiliary call per shortened point generator. The proof retains the same constant in the exponent as the earlier single-board estimate. -/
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

theorem growth : 7 * Real.logb 2 n ≤ KnownBoard.exponent n ε := by
  let z := (tableZ n ε : ℝ)
  let d := Real.logb 2 n
  have e : 16 ≤ z := w.large
  have t : z^15 ≤ d := w.ready.fit
  have h := Entropy.Window.lg_ge w.big
  have p : 0 < d := zero_lt_one.trans_le h
  have q : 7 * d^ε ≤ d :=
    (mul_le_mul_of_nonneg_left w.raised (by norm_num : (0:ℝ) ≤ 7)).trans
      ((mul_le_mul_of_nonneg_right (show (7:ℝ) ≤ z by linarith)
        (sq_nonneg z)).trans (by rw [←pow_succ']; exact (pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : 3 ≤ 15)).trans t))
  change 7*d ≤ d ^ ((2:ℝ)-ε)
  rw [Real.rpow_sub p,Real.rpow_two,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left q p.le]

theorem reserve_plus : ((6*costLog n^2 : ℕ) : ℝ) + 1 ≤ (2:ℝ)^KnownBoard.exponent n ε := by
  have r : 6*costLog n^2 + 1 ≤ 2^(3+2*costLog n) := by
    rw [pow_add,Nat.mul_comm 2 (costLog n),pow_mul]
    have big : 0 < costLog n := by unfold costLog; omega
    refine le_trans ?_ (Nat.mul_le_mul le_rfl
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := costLog n)).le 2))
    norm_num
    nlinarith
  rw [← Nat.cast_one (R := ℝ),←Nat.cast_add]
  refine (Nat.cast_le.mpr r).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have k := cost_upper (show 0 < n by have := w.big; omega)
  linarith [growth w,Entropy.Window.lg_ge w.big]

theorem reserve : ((6*costLog n^2 : ℕ) : ℝ) ≤ (2:ℝ)^KnownBoard.exponent n ε :=
  (le_add_of_nonneg_right zero_le_one).trans (reserve_plus w)

end QIso.AxisLift

