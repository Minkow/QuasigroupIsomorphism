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

theorem degree_large {m : ℕ} (s : 5 ≤ m) (p : 2 ≤ q) (u : q^m ≤ d) : 25 ≤ d := by
  exact (show 25 ≤ 2^5 by decide).trans ((Nat.pow_le_pow_right (by decide) s).trans
    ((Nat.pow_le_pow_left p m).trans u))

theorem polar_log (h : 11 ≤ n) (p : 2 ≤ q) (u : 15*q^(n-3) ≤ 16*d)
    (c : a^2 ≤ q^(n*(n+1)+4)) (v : 0 < a) : lg a ≤ budget d := by
  have z := one_bit p
  have b : (11:ℝ) ≤ n := by exact_mod_cast h
  have s : 32*((n:ℝ)*(n+1)+4) ≤ (8*n-25)*(8*n-17) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 2*(n:ℝ)-1 by linarith)]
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
  have w := mul_le_mul lo (show 8*(n:ℝ)-17 ≤ 8*(1+lg d) by linarith)
    (by linarith) (by linarith)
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
