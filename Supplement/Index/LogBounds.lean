import Supplement.Primitive.Estimates

/-!
# Converting classical order and degree bounds

For dimension at least five the binary estimate gives
log₂ d ≥ n - 1/4. This pays for the graph automorphism even
in the case of the smallest field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Primitive
variable {a d n q : ℕ}

theorem ten_log (e : 120 ≤ d) (c : a ≤ 3 * 2^53) (v : 0 < a) :
    lg a ≤ budget d := by
  have r := monotone v c
  have s := monotone (a := 3^32) (b := 2^51) (by decide) (by decide)
  have t := floor_bits (n := 120^32) (k := 221) (by decide)
  have u := monotone (by decide) e
  rw [lg_mul (by decide) (by positivity),lg_pow,show lg 2 = 1 by simp [lg]] at r
  rw [lg_pow,lg_pow,show lg 2 = 1 by simp [lg]] at s
  rw [lg_pow] at t
  push_cast at r s t
  have l : (221:ℝ) ≤ 32*lg d := by linarith
  unfold budget
  linarith [mul_self_le_mul_self (by norm_num) l]

theorem polar_log (h : 9 ≤ n) (p : 2 ≤ q) (room : 11 ≤ n ∨ 3 ≤ q) (u : 15*q^(n-3) ≤ 16*d)
    (c : a^2 ≤ q^(n*(n+1)+4)) (v : 0 < a) : lg a ≤ budget d := by
  have z := one_bit p
  have b : (9:ℝ) ≤ n := by exact_mod_cast h
  have r := monotone (pow_pos v _) c
  rw [lg_pow,lg_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_add] at r
  push_cast at r
  have k := floor_bits (n := 15^8) (k := 31) (by decide)
  rw [lg_pow] at k
  have pos : 0 < 15*q^(n-3) := by positivity
  have dp : 0 < d := by omega
  have t := monotone pos u
  rw [lg_mul (by decide) (by positivity),lg_mul (by decide) dp,lg_pow,
    Nat.cast_sub (by omega : 3 ≤ n)] at t
  have scale : lg 16 = 4 := by
    rw [show (16:ℕ) = 2^4 by decide,lg_pow,show lg 2 = 1 by simp [lg]]
    norm_num
  rw [scale] at t
  push_cast at t k
  have lo : (8*(n:ℝ)-25)*lg q ≤ 8*lg d := by linarith
  have x := mul_le_mul_of_nonneg_left z (show 0 ≤ 8*(n:ℝ)-25 by linarith)
  have w := mul_le_mul lo (le_refl (8*(1+lg d))) (by linarith) (by linarith)
  have s : 32*((n:ℝ)*(n+1)+4) ≤ (8*n-25)*(8*(1+lg d)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (show 8+(8*(n:ℝ)-25)*lg q ≤ 8*(1+lg d)
      by linarith) (show 0 ≤ 8*(n:ℝ)-25 by linarith))
    rcases room with hi|q3
    · have l : (11:ℝ) ≤ n := by exact_mod_cast hi
      apply le_trans (b := (8*(n:ℝ)-25)*(8*n-17))
      · nlinarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 2*(n:ℝ)-1 by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have t3 := floor_bits (n := q^2) (k := 3)
      ((show 2^3 ≤ 3^2 by decide).trans (Nat.pow_le_pow_left q3 _))
    rw [lg_pow] at t3
    push_cast at t3
    have y := mul_le_mul_of_nonneg_left t3 (show 0 ≤ 8*(n:ℝ)-25 by linarith)
    apply le_trans (b := (8*(n:ℝ)-25)*(12*n-30))
    · nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ (n:ℝ) by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  unfold budget
  linarith [mul_le_mul_of_nonneg_right s (by linarith : 0 ≤ lg q)]

theorem linear_log (h : 4 < n) (p : 3 ≤ q) (u : q^(n-1) ≤ d)
    (c : a ≤ 2*q^(n^2)) (v : 0 < a) : lg a ≤ budget d := by
  have b : (5:ℝ) ≤ n := by exact_mod_cast h
  have z : 3 ≤ 2*lg q := by
    have t := floor_bits (n := q^2) (k := 3)
      ((show 2^3 ≤ 3^2 by decide).trans (Nat.pow_le_pow_left p _))
    simpa [lg_pow] using t
  have t := power_cost (by omega) u
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at t
  have r := monotone v c
  rw [lg_mul (by decide) (pow_pos (by omega) _),lg_pow,show lg 2 = 1 by simp [lg]] at r
  push_cast at r
  have s : 2*((n:ℝ)^2+2) ≤ (n-1)*(3*n-1) := by nlinarith
  have k := mul_le_mul_of_nonneg_left z (show 0 ≤ (n:ℝ)-1 by linarith)
  have w := mul_le_mul t (show 3*(n:ℝ)-1 ≤ 2*(1+lg d) by linarith)
    (by linarith) (by nlinarith)
  unfold budget
  linarith [mul_le_mul_of_nonneg_right s (by linarith : 0 ≤ lg q)]

theorem binary_margin (h : 4 < n) (u : 2*(2^(n-1)-1) ≤ d) :
    4*(n:ℝ)-1 ≤ 4*lg d := by
  have p : 16 ≤ 2^(n-1) := (show 16 ≤ 2^4 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have k : 7*2^(n-1) ≤ 2^2*d := by omega
  have z := floor_bits (n := 7^4) (k := 11) (by decide)
  rw [lg_pow] at z
  have t := monotone (by positivity) k
  have dp : 0 < d := by omega
  rw [lg_mul (by decide) (by positivity),lg_mul (by positivity) dp,lg_pow,lg_pow,
    show lg 2 = 1 by simp [lg],Nat.cast_sub (by omega : 1 ≤ n)] at t
  push_cast at t z
  linarith

theorem binary_log (h : 4 < n) (u : 2*(2^(n-1)-1) ≤ d)
    (c : a ≤ 2*2^(n^2)) (v : 0 < a) : lg a ≤ budget d := by
  have b : (5:ℝ) ≤ n := by exact_mod_cast h
  have r := monotone v c
  rw [lg_mul (by decide) (by positivity),lg_pow,show lg 2 = 1 by simp [lg]] at r
  push_cast at r
  have t := binary_margin h u
  unfold budget
  nlinarith [mul_self_le_mul_self (by linarith) t]

end QIso.Supplement.Index
