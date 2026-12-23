import Quasigroup.FibrePriceCount
import Quasigroup.NameVisitInvoice

/-! Absorb the fixed-parameter row tests without changing the exponent saving. The scale is bounded by a single copy of the main exponential for every allowed value of k. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePrice
open Clifford PrimeCuts KnownBoard
universe u
variable {n k c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 15000

theorem one (big : 2 ≤ n) (k : ℕ) : per n k ≤ (scale n k)^12 := by
  let R := scale n k
  have x : n + 4 ≤ R := (basics big k).2.1
  have b : n ≤ R := by omega
  have a : n^k ≤ R := le_max_right _ _
  have left : n^(2*3+k*3) ≤ R^9 := by
    rw [pow_add,pow_mul n k]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left b _) (Nat.pow_le_pow_left a _)).trans_eq (by ring)
  have right : (n+1)*(1+n^2) ≤ R^3 :=
    (Nat.mul_le_mul (by omega : n+1 ≤ R) (by nlinarith : 1+n^2 ≤ R^2)).trans_eq (by ring)
  exact (Nat.mul_le_mul left right).trans_eq (by unfold R; ring)

variable (w : NameBoard.Ready n c ε) (top : k ≤ tableZ n ε^6)
include w top

theorem factor : (scale n k : ℝ) ≤ (2:ℝ)^KnownBoard.exponent n ε := by
  rw [scale,Nat.cast_max]
  exact max_le (by simpa using NameVisit.reserve w) (BatchFee.tuples w top)

theorem reserve : ((count n k*per n k:ℕ):ℝ) ≤ NameBoard.budget n (BatchFee.step c) ε := by
  have h : count n k*per n k ≤ (scale n k)^21 :=
    (Nat.mul_le_mul (number w.core.big k) (one w.core.big k)).trans_eq (by ring)
  have q := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_pow] at q
  refine q.trans ((pow_le_pow_left₀ (by positivity) (factor w top) 21).trans ?_)
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [BatchFee.gap]
  norm_num
  nlinarith [exponent_ge w.core.toWindow,KnownBoard.coeff_nn c]

end QIso.FibrePrice

