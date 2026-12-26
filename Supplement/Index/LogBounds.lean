import Supplement.Primitive.Estimates

/-!
# Converting classical order and degree bounds

The binary linear case uses the factor three in the two-row
estimate. Keeping seven copies clears the rational logarithmic
margin needed to charge the graph automorphism.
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

theorem polar_log (h : 35 < n) (p : 2 ≤ q) (u : q^(n-8) ≤ d)
    (c : a^2 ≤ q^(n*(n+1)+4)) (v : 0 < a) : lg a ≤ budget d := by
  have z := one_bit p
  have t := power_cost (by omega) u
  rw [Nat.cast_sub (by omega : 8 ≤ n),Nat.cast_ofNat] at t
  have r := monotone (pow_pos v _) c
  rw [lg_pow,lg_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_add] at r
  push_cast at r
  have b : (36:ℝ) ≤ n := by exact_mod_cast h
  have s : (n:ℝ)*(n+1)+4 ≤ 2*(n-8)*(n-7) := by nlinarith
  have k := mul_le_mul_of_nonneg_left z (show 0 ≤ (n:ℝ)-8 by linarith)
  have w := mul_le_mul t (show (n:ℝ)-7 ≤ 1+lg d by linarith)
    (by linarith) (by nlinarith)
  unfold budget
  linarith [mul_le_mul_of_nonneg_right s (by linarith : 0 ≤ lg q)]

theorem linear_log (h : 35 < n) (p : 3 ≤ q) (u : q^(n-3) ≤ d)
    (c : a ≤ 2*q^(n^2+1)) (v : 0 < a) : lg a ≤ budget d := by
  have b : (36:ℝ) ≤ n := by exact_mod_cast h
  have z : 3 ≤ 2*lg q := by
    have t := floor_bits (n := q^2) (k := 3)
      ((show 2^3 ≤ 3^2 by decide).trans (Nat.pow_le_pow_left p _))
    simpa [lg_pow] using t
  have t := power_cost (by omega) u
  rw [Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_ofNat] at t
  have r := monotone v c
  rw [lg_mul (by decide) (pow_pos (by omega) _),lg_pow,show lg 2 = 1 by simp [lg]] at r
  push_cast at r
  have s : 2*((n:ℝ)^2+2) ≤ (n-3)*(3*n-7) := by nlinarith
  have k := mul_le_mul_of_nonneg_left z (show 0 ≤ (n:ℝ)-3 by linarith)
  have w := mul_le_mul t (show 3*(n:ℝ)-7 ≤ 2*(1+lg d) by linarith)
    (by linarith) (by nlinarith)
  unfold budget
  linarith [mul_le_mul_of_nonneg_right s (by linarith : 0 ≤ lg q)]

theorem binary_margin (h : 35 < n) (u : 3*(2^(n-2)-1) ≤ d) :
    7*(n:ℝ)-3 ≤ 7*lg d := by
  have p : 192 ≤ 2^(n-2) := (show 192 ≤ 2^8 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have k : 191*2^(n-2) ≤ 2^6*d := by omega
  have z := floor_bits (n := 191^7) (k := 53) (by norm_num)
  rw [lg_pow] at z
  have t := monotone (by positivity) k
  have dp : 0 < d := by omega
  rw [lg_mul (by decide) (by positivity),lg_mul (by positivity) dp,lg_pow,lg_pow,
    show lg 2 = 1 by simp [lg],Nat.cast_sub (by omega : 2 ≤ n)] at t
  push_cast at t z
  linarith

theorem binary_log (h : 35 < n) (u : 3*(2^(n-2)-1) ≤ d)
    (c : a ≤ 2*2^(n^2+1)) (v : 0 < a) : lg a ≤ budget d := by
  have b : (36:ℝ) ≤ n := by exact_mod_cast h
  have r := monotone v c
  rw [lg_mul (by decide) (by positivity),lg_pow,show lg 2 = 1 by simp [lg]] at r
  push_cast at r
  have t := binary_margin h u
  unfold budget
  nlinarith [mul_self_le_mul_self (by linarith) t]

end QIso.Supplement.Index
