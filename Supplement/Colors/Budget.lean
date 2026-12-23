import Quasigroup.FibreScaleOrder
import Quasigroup.BatchVisitRate

/-!
# The two color arrays fit in the per-comparison budget

These are position counts. A color can have an arbitrary value. Its
encoding length does not enter this charge.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Colors
open KnownBoard Clifford PrimeCuts
variable {n c : ℕ} {ε : ℝ} (w : FibreScale.Ready n c ε)
include w

theorem slots : 2 * NameBoard.width n ε ≤ tableZ n ε ^ 6 := by
  have b := w.toReady.many
  have m := Nat.mul_le_mul_left (tableZ n ε) (Nat.pow_le_pow_left b 5)
  rw [←pow_succ',show (5:ℕ)+1 = 6 from rfl] at m
  unfold NameBoard.width NameBoard.cut
  omega

theorem degree :
    (NameBoard.limit n ε : ℝ) ≤ (2:ℝ)^KnownBoard.exponent n ε := by
  rw [NameBoard.limit,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul]
  apply le_trans _ (BatchFee.roots w.toReady (slots w))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (FibreScale.rounding w) (by positivity)).trans_eq (by ring)

theorem arrays {m t : ℕ} (cap : m ≤ NameBoard.limit n ε)
    (p : (t : ℝ) ≤ NameBoard.budget n c ε) :
    ((t+2*m : ℕ) : ℝ) ≤ BatchVisit.rate n c ε := by
  let B := NameBoard.budget n (BatchFee.step c) ε
  have e : 0 ≤ KnownBoard.exponent n ε := by linarith [exponent_ge w.core.toWindow]
  have slots' : (m : ℝ) ≤ B := by
    refine (Nat.cast_le.mpr cap).trans ((degree w).trans ?_)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact le_mul_of_one_le_left e (by linarith [KnownBoard.coeff_nn (BatchFee.step c)])
  have k : (t : ℝ) ≤ B := p.trans (BatchVisit.high w.toReady)
  have b : 2 ≤ (n : ℝ) := by exact_mod_cast w.core.big
  have h : 0 ≤ B := by unfold B NameBoard.budget; positivity
  change _ ≤ ((n:ℝ)+2)*B
  push_cast
  nlinarith

end QIso.Supplement.Colors
