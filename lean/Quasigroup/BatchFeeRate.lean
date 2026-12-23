import Quasigroup.BatchFeeShift

/-! Charge all root assignments of one record comparison. The factor n^k contributes at most one copy of the main exponent for k ≤ z^6. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchFee
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

variable (w : NameBoard.Ready n c ε)
include w

theorem high : NameBoard.budget n c ε ≤ fee n (step c) ε := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [gap]
  linarith [exponent_ge w.core.toWindow]

theorem product (u : k ≤ tableZ n ε ^ 6) :
    ((n^k:ℕ):ℝ)*BatchRoot.unit n c ε ≤ fee n (step c) ε := by
  let D := KnownBoard.exponent n ε
  let R := (2:ℝ)^D
  let B := NameBoard.budget n c ε
  have d : 1 ≤ D := exponent_ge w.core.toWindow
  have p : 2 ≤ R := by
    exact (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) d)
  have b : 1 ≤ B := Real.one_le_rpow (by norm_num)
    (mul_nonneg (by linarith [KnownBoard.coeff_nn c]) (by linarith))
  have t : ((n+4:ℕ):ℝ) ≤ R := by simpa using NameVisit.reserve w
  have low : BatchRoot.unit n c ε ≤ R*(R*B) := by
    change 1 + ((n+4:ℕ):ℝ)*B ≤ R*(R*B)
    have one := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ R) b
    have y := mul_le_mul_of_nonneg_right t (by linarith : 0 ≤ B)
    have q := mul_le_mul_of_nonneg_right p (by linarith : 0 ≤ R*B)
    linarith
  refine (mul_le_mul (tuples w u) low (by unfold BatchRoot.unit NameBoard.budget; positivity)
      (by positivity)).trans ?_
  change R*(R*(R*B)) ≤ _
  unfold R B NameBoard.budget fee
  rw [←Real.rpow_add (by norm_num : (0:ℝ) < 2),←Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ←Real.rpow_add (by norm_num : (0:ℝ) < 2),gap]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold D at *
  linarith
end QIso.BatchFee

