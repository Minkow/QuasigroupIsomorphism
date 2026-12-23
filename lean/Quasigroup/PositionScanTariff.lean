import Quasigroup.PositionScanUnits

/-! Use a single integer exponent for both kinds of requests. The constants are independent of every degree, subgroup size and representation rank. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open PrimeCuts
universe u
variable {d z L B c W x t h n : ℕ}
set_option maxHeartbeats 830000

theorem pair {a b k t : ℕ} (p : 0 < t) (u : a ≤ 2^(k*t)) (v : b ≤ 2^(k*t)) :
    a+b ≤ 2^((k+1)*t) := by
  refine (Nat.add_le_add u v).trans ?_
  rw [← Nat.mul_two,← pow_succ,Nat.succ_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem per_group (c : ℕ) (p : 0 < x) (e : h ≤ units x) (b : n ≤ 2^units x) :
    tariff x c (2^h) + n ≤ 2^((Factors.Common.exponent c+30)*units x) := by
  let k := Factors.Common.exponent c
  let t := units x
  have a : 0 < t := p.trans_le (linear p)
  have y : 2^h ≤ 2^t := Nat.pow_le_pow_right (by decide) e
  have w : 2^h+1 ≤ 2^(2*t) := by
    have y' := pair (k := 1) a (show 2^h ≤ 2^(1*t) by simpa using y)
      (show 1 ≤ 2^(1*t) from Nat.pow_pos (by decide))
    exact y'
  apply pair (k := k+29) a
  · apply pair (k := k+28) a
    · rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul e (show k+2 ≤ k+28 by omega)).trans_eq (Nat.mul_comm _ _))
    · refine (Nat.mul_le_mul (Nat.mul_le_mul w (rate_bound p)) (Nat.pow_le_pow_left y _)).trans ?_
      rw [←pow_mul,←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change 2*t + 25*t + t*(k+1) ≤ (k+28)*t
      exact le_of_eq (by ring)
  · exact b.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega)))

end QIso.PositionScan

