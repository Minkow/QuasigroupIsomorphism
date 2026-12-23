import Quasigroup.ZScale

/-! An integer envelope for the entropy budget. Bounding the
logarithm of a polynomial by a linear function of z also accounts
for the ceiling in the number of digits. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry.ZScale
open FSize Entropy Window
variable {z p k : ℕ}

theorem gap (hz : 0 < z) : gapCap (depth z) (bound z) ≤ ((10^21*z^6 : ℕ):ℝ) := by
  let j := B z + 4 + 3*L z*(B z+L z)
  have h : 1+j*(8*z) ≤ 10^21*z^6 := by
    have e : j*(8*z) ≤ 8*10^20*z^6 :=
      (Nat.mul_le_mul_right (8*z) (degree hz)).trans_eq (by ring)
    have := Nat.le_self_pow (by decide : 6 ≠ 0) z
    norm_num at e ⊢
    omega
  rw [gapCap,logarithm]
  exact_mod_cast h

theorem count (hz : 0 < z) :
    countScale (gapCap (depth z) (bound z)) ≤ 2*10^21*z^6 := by
  have e := Nat.ceil_le.mpr (gap hz)
  have := Nat.le_self_pow (by decide : 6 ≠ 0) z
  unfold countScale
  norm_num
  omega

theorem digits (hp : 0 < p) (h : p ≤ 2^k) : lg p ≤ k := by
  apply Nat.ceil_le.mpr
  have le : (p:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast h
  have a := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) le
  rwa [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at a

theorem prime_bits (z : ℕ) : lg (2*bound z^3) ≤ 1+24*z := by
  unfold bound
  apply digits (by positivity)
  rw [← pow_mul,show 1+24*z = 1+8*z*3 by ring,pow_add,pow_one]

theorem count_bits (hz : 0 < z) :
    lg (2*countScale (gapCap (depth z) (bound z))) ≤ 72+6*z := by
  apply digits (by unfold countScale; omega)
  have e : 4*10^21*z^6 ≤ 2^(72+6*z) := by
    rw [pow_add,mul_comm 6 z,pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have t := count hz
  norm_num at t e ⊢
  omega

theorem cost (hz : 0 < z) : wordCost (depth z) (bound z) ≤ 10^24*z^7 := by
  have bits : complexity (2*bound z^3) (gapCap (depth z) (bound z)) ≤ 110*z := by
    unfold complexity
    have := count_bits hz
    have := prime_bits z
    omega
  refine (Nat.mul_le_mul (count hz) bits).trans ?_
  rw [show 2*10^21*z^6*(110*z) = 220*10^21*z^7 by ring]
  exact Nat.mul_le_mul_right _ (by decide)

theorem radius (hz : 0 < z) {K : ℝ} (hp : 0 < p) (le : p ≤ 2*bound z^3)
    (h : K ≤ gapCap (depth z) (bound z)) : limit p K ≤ 10^35*z^7 := by
  have t := (budget_mono hp le h).trans (cost hz)
  unfold limit
  norm_num at t ⊢
  omega

end QIso.Geometry.ZScale
