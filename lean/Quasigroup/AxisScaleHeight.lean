import Quasigroup.AxisScaleReady

/-! One height for the permutation bases and coefficient primes. Its logarithm is linear in d at a growing multiplier. The matrix volume still uses the original d. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Clifford PrimeCuts
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 18200
set_option synthInstance.maxHeartbeats 307000

variable (w : FibreScale.Ready n c ε)
include w

variable (top : k ≤ tableZ n ε^6)

def height (n : ℕ) (ε : ℝ) := 8*tableZ n ε^7*costLog n

theorem tall : 4*(2*costLog n) ≤ height n ε := by
  have h := Nat.one_le_pow 7 (tableZ n ε) (window w).positive
  unfold height
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem high : 0 < height n ε :=
  (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _))).trans_le (tall w)

theorem enlarge_le : FibreScale.enlarge n ε ≤ 2^(tableZ n ε^7*costLog n) := by
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (KnownBoard.binary w.core.big) _

theorem whole : FibreScale.enlarge n ε + (FibreScale.enlarge n ε)^2 ≤ 2^height n ε := by
  let x := tableZ n ε^7*costLog n
  have e : FibreScale.enlarge n ε ≤ 2^x := enlarge_le w
  have p : 0 < x := Nat.mul_pos (Nat.pow_pos (window w).positive) (Nat.succ_pos _)
  have g : 2^x ≤ (2^x)^2 := Nat.le_self_pow (by decide) _
  refine (Nat.add_le_add (e.trans g) (Nat.pow_le_pow_left e _)).trans ?_
  rw [←two_mul,←pow_mul,←pow_succ',height,Nat.mul_assoc 8]
  exact Nat.pow_le_pow_right (by decide) (show x*2+1 ≤ 8*x by omega)

theorem single : FibreScale.enlarge n ε ≤ 2^height n ε :=
  (Nat.le_add_right _ _).trans (whole w)

include top in
theorem single_slot : n^k ≤ FibreScale.enlarge n ε :=
  Nat.pow_le_pow_right (by have := w.core.big; omega)
    (top.trans (Nat.pow_le_pow_right (window w).positive (by decide)))

end QIso.AxisScale

