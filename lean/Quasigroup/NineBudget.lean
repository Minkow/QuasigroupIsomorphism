import Quasigroup.SolubleExp

/-! Arithmetic for the elementary linear order bound. Four bits of
slack pay for the permutation of blocks one level up. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Subgroup Factors
universe u

theorem big_log (r : ℕ) (h : 9 ≤ r) :
    (r+1)^20 * 16 ≤ (2^r)^8 := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    have z := Nat.pow_le_pow_left (show 4*(r+2) ≤ 5*(r+1) by omega) 20
    rw [mul_pow,mul_pow] at z
    rw [pow_succ 2 r,mul_pow]
    change (r+2)^20 * 16 ≤ _
    omega

theorem square_small {r : ℕ} (h : 9 ≤ r) :
    (r+1)*(r+1) < 2^r := by
  by_contra! e
  have z := Nat.pow_le_pow_left e 10
  rw [←sq,←pow_mul (r+1)] at z
  have k : (2^r)^8 ≤ (2^r)^10 :=
    Nat.pow_le_pow_right (by positivity) (by decide)
  have u : 0 < (2^r)^10 := by positivity
  have t := big_log r h
  norm_num only [Nat.reduceMul] at z
  omega

theorem big_price {r n : ℕ} (h : 9 ≤ r) (b : 2^r ≤ n) :
    ((r+1)*(r+1))^(9+1)*n*2^4 ≤ n^9 := by
  have c := (big_log _ h).trans (Nat.pow_le_pow_left b 8)
  rw [←sq,←pow_mul,mul_right_comm _ n,pow_succ n 8]
  exact Nat.mul_le_mul_right n c

theorem short_price {n : ℕ} (two : 2 ≤ n) (h : Nat.log 2 n < 9) :
    n^(Nat.log 2 n)*2^4 ≤ n^9 := by
  by_cases large : 16 ≤ n
  · rw [pow_succ n 8]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) large
  have c : Nat.log 2 n < 4 := Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : n > 0) (by omega : Nat.log 2 n ≤ 5))
    (Nat.pow_le_pow_left two 4)).trans (by rw [←pow_add])

variable {H E : Type u} [Group H] [Group E] [Finite H] [Finite E]

theorem in_bits (small : Nat.card H * 2^4 ≤ Nat.card E ^ 9) :
    bits H ≤ 9*bits E - 4 := by
  have h : (Nat.card H : ℝ) * 2^4 ≤ (Nat.card E : ℝ)^9 := by exact_mod_cast small
  have p := Nat.card_pos (α := E)
  have q := Nat.card_pos (α := H)
  have f := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at f
  unfold bits
  norm_num only [Nat.cast_ofNat,mul_one] at f
  exact le_sub_iff_add_le.mpr f

theorem from_bits (small : bits H ≤ 9*bits E - 4) :
    Nat.card H ≤ Nat.card E ^ 9 := by
  have p := Nat.card_pos (α := E)
  have q := Nat.card_pos (α := H)
  have c : (Nat.card H : ℝ) ≤ (Nat.card E : ℝ)^9 := by
    apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2)
      (by positivity) (by positivity)).mp
    rw [Real.logb_pow]
    norm_num only [Nat.cast_ofNat]
    exact small.trans (sub_le_self _ (by norm_num))
  exact_mod_cast c

end QIso.Soluble.Linear
