import Supplement.Primitive.Budget

/-!
# The small-dimensional component estimates

Let d be the faithful degree and b the order in bits. For dimension
two we use b ≤ 5 + 4 log₂ d. In dimensions three and four the
corresponding estimate is 3b ≤ 3 + 16 log₂ d. At d ≤ 6 use the
actual acting group inside the symmetric group. For d < 25 only
the bound on the wreath square is required.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Index
open Primitive Factors
universe u v
variable {q d a n : ℕ} {b : ℝ}

theorem small_cost (min : 5 ≤ d) (tiny : d ≤ 6 → b ≤ 10)
    (bound : b ≤ 5+4*lg d ∨ 3*b ≤ 3+16*lg d) : ComponentCost d b := by
  constructor
  · intro h
    have r := floor_bits (k := 23) (n := d^5)
      ((show 2^23 ≤ 25^5 by decide).trans (Nat.pow_le_pow_left h _))
    rw [lg_pow] at r
    push_cast at r
    have e : 0 ≤ (5*lg d-23)^2 := sq_nonneg _
    unfold budget
    rcases bound with l|l <;> nlinarith
  intro _
  rw [budget,lg_pow,Nat.cast_ofNat]
  by_cases k : d ≤ 6
  · have r := floor_bits (k := 9) (n := d^4)
      ((show 2^9 ≤ 5^4 by decide).trans (Nat.pow_le_pow_left min _))
    rw [lg_pow] at r
    push_cast at r
    nlinarith [tiny k,sq_nonneg (4*lg d-9)]
  have r := floor_bits (k := 11) (n := d^4)
    ((show 2^11 ≤ 7^4 by decide).trans (Nat.pow_le_pow_left (show 7 ≤ d by omega) _))
  rw [lg_pow] at r
  push_cast at r
  rcases bound with l|l <;> nlinarith [sq_nonneg (4*lg d-11)]

theorem at_most_six {J : Type u} [Group J] [Finite J] {X : Type v} [Finite X]
    (ρ : J →* Equiv.Perm X) (h : Function.Injective ρ) (small : Nat.card X ≤ 6) :
    bits J ≤ 10 := by
  have u := Nat.card_le_card_of_injective _ h
  rw [Nat.card_perm] at u
  have e := monotone Nat.card_pos (u.trans
    ((Nat.factorial_le small).trans (by decide : (6:ℕ).factorial ≤ 2^10)))
  rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one,Nat.cast_ofNat] at e
  exact e

theorem line_log (size : 1 < q) (deg : q ≤ 2*d) (cost : a ≤ 2*q^(2^2))
    (p : 0 < a) : lg a ≤ 5+4*lg d := by
  have l := monotone (by omega) deg
  have m := monotone p cost
  rw [lg_mul (by decide) (by omega),show lg 2 = 1 by simp [lg]] at l
  rw [lg_mul (by decide) (by positivity),lg_pow,show lg 2 = 1 by simp [lg]] at m
  push_cast at m
  linarith

theorem short_log (size : 1 < q) (low : 2 < n) (high : n ≤ 4) (deg : q^(n-1) ≤ d)
    (cost : a ≤ 2*q^(n^2)) (p : 0 < a) : 3*lg a ≤ 3+16*lg d := by
  have l := power_cost (by omega) deg
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at l
  have m := monotone p cost
  rw [lg_mul (by decide) (by positivity),lg_pow,show lg 2 = 1 by simp [lg]] at m
  push_cast at m
  have r : (3:ℝ) ≤ n := by exact_mod_cast low
  have s : (n:ℝ) ≤ 4 := by exact_mod_cast high
  have t : 3*(n:ℝ)^2 ≤ 16*(n-1) := by nlinarith
  have u := mul_le_mul_of_nonneg_right t (by linarith [one_bit size] : 0 ≤ lg q)
  linarith

end QIso.Supplement.Index
