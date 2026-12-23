import Quasigroup.FibreResidualBudget

/-! Charge one system, its returned direction list, and every final-derived probe on this list. The remaining prime solver has a separate fee. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing FibreScale KnownBoard Clifford PrimeCuts
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 320000
variable (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
include w

def work (r m a : ℕ) := 1+r+(a+1)*m

include top in
theorem payable {r m a : ℕ} (h : r ≤ bound n ε) (i : m ≤ bound n ε) (j : a ≤ steps n k) :
    (work r m a:ℝ) ≤ KnownBoard.fee n c ε := by
  let R := FibreScale.base n ε
  have lo : 2 ≤ R := FibreScale.two w
  have t : 1 ≤ R^8 := one_le_pow₀ (by linarith)
  have e : (r:ℝ) ≤ R^8 := (Nat.cast_le.mpr h).trans (bound_le w)
  have f : (m:ℝ) ≤ R^8 := (Nat.cast_le.mpr i).trans (bound_le w)
  have g : (a:ℝ) ≤ R := (Nat.cast_le.mpr j).trans (steps_le w top)
  have p : (1:ℝ)+r ≤ R^9 := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ R^8)]
  have q : ((a:ℝ)+1)*m ≤ R^10 := by
    rw [show R^10 = R^2*R^8 by ring]
    exact mul_le_mul (by nlinarith) f (by positivity) (by positivity)
  rw [work,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  refine (add_le_add p q).trans (le_trans ?_ (large w))
  have u : R^9 ≤ R^10 := pow_le_pow_right₀ (by linarith) (by decide)
  refine le_trans (b := R^11) ?_ (pow_le_pow_right₀ (by linarith) (by decide))
  rw [pow_succ R 10]
  nlinarith [mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ R^10)]

theorem sum_fee :
    KnownBoard.fee n c ε + KnownBoard.fee n c ε ≤ KnownBoard.fee n (BatchFee.step c) ε := by
  have h := FibreScale.two w
  rw [←two_mul]
  refine (mul_le_mul_of_nonneg_right h (by unfold KnownBoard.fee; positivity)).trans ?_
  unfold FibreScale.base KnownBoard.fee
  rw [←Real.rpow_add (by norm_num),BatchFee.gap]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [exponent_ge w.core.toWindow]

end QIso.FibreResidual

