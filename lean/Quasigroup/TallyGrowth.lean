import Quasigroup.TallyBatch

/-! Bounding the cost of one proposal by a fixed power without replacing a term in growing z by a hidden constant. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Follow.Tally
open Geometry.ZScale Agenda
variable {n z : ℕ} (j : Ready n z)
include j

theorem param : z ≤ n := by
  have d : (z:ℝ) ≤ Real.logb 2 n := by
    have p : 1 ≤ (z:ℝ) := by exact_mod_cast j.largeZ.pos
    simpa only [pow_one] using
      (pow_le_pow_right₀ p (by decide : 1 ≤ 15)).trans j.fit
  have a := j.lowerN
  have h : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have g := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) d
  rw [Real.rpow_logb (by norm_num) (by norm_num) h,Real.rpow_natCast] at g
  exact Nat.lt_two_pow_self.le.trans (by exact_mod_cast g)

theorem load_small : load n z+3 ≤ n^13 := by
  have a : 1 ≤ n := Nat.le_trans (by decide) j.lowerN
  have h : load n z + 3 ≤ load n n + 3 := by
    unfold load
    have := param j
    gcongr
  apply h.trans
  have u : 25 ≤ n^5 := (show 25 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left j.lowerN 5)
  calc
    _ = 9+3*n^2+n^3+6*n^7+6*n^8 := by unfold load; ring
    _ ≤ 25*n^8 := by
      have v (i : ℕ) (b : i ≤ 8) := Nat.pow_le_pow_right a b
      have t : 1 ≤ n^8 := one_le_pow₀ a
      have := v 2 (by decide)
      have := v 3 (by decide)
      have := v 7 (by decide)
      omega
    _ ≤ n^5*n^8 := Nat.mul_le_mul_right _ u
    _ = _ := by rw [← pow_add]

theorem allowance_small : allowance n z ≤ cap n z*n^13 := by
  have pos : 1 ≤ cap n z := one_le_pow₀ (Nat.le_trans (by decide) j.lowerN)
  have u := Nat.mul_le_mul_left (cap n z) (load_small j)
  rw [mul_add] at u
  unfold allowance
  omega

end QIso.Follow.Tally

