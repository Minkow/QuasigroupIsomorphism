import Quasigroup.FibreEntrySize

/-! A uniform integer allowance for one reconstruction scan and for the number of scans in the derivation. The exponent in the order bound enters only through its logarithm. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePrice
open Clifford PrimeCuts KnownBoard
universe u
variable {n k c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 15000

def scale (n k : ℕ) := max (n+4) (n^k)
def per (n k : ℕ) := n^(2*3+k*3)*((n+1)*(1+n^2))
def count (n k : ℕ) := (2+6*(costLog n*k*n))*(FibreEntry.exponent n+2)

variable (big : 2 ≤ n)
include big

theorem basics (k : ℕ) :
    6 ≤ scale n k ∧ n+4 ≤ scale n k ∧ costLog n ≤ scale n k ∧ k ≤ scale n k := by
  have p : k ≤ n^k := (Nat.le_of_lt (Nat.lt_two_pow_self (n := k))).trans
    (Nat.pow_le_pow_left big _)
  have u := Nat.log2_le_self n
  unfold costLog scale
  omega

theorem number (k : ℕ) : count n k ≤ (scale n k)^9 := by
  let R := scale n k
  obtain ⟨(b : 6 ≤ R),x,y,z⟩ := basics big k
  have h : n ≤ R := by omega
  have high : 9 ≤ R^2 := by nlinarith
  have d : 1 ≤ R^2 := by omega
  have e : 1 ≤ R^3 := Nat.one_le_pow _ R (by omega)
  have m : costLog n*k*n ≤ R^3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul y z) h).trans_eq (by ring)
  have f : 2+6*(costLog n*k*n) ≤ R^5 := by
    have q := Nat.mul_le_mul_right (R^3) high
    rw [show R^5 = R^2 * R^3 by ring]
    omega
  have g : FibreEntry.exponent n + 2 ≤ R^4 := by
    have q := Nat.mul_le_mul_right (R^2) high
    have u : 6*costLog n*costLog n ≤ 6*R^2 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ y) y).trans_eq (by ring)
    have v : costLog n*n ≤ R^2 := (Nat.mul_le_mul y h).trans_eq (by ring)
    rw [FibreEntry.exponent,show R^4 = R^2 * R^2 by ring]
    omega
  exact (Nat.mul_le_mul f g).trans_eq (by unfold R; ring)

end QIso.FibrePrice

