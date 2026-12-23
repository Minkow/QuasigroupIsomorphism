import Quasigroup.SimpleSize
import Mathlib.Data.Nat.Choose.Factorization

/-! A faithful permutation action of an alternating power already pays for the sum of the alternating degrees. Only divisibility of orders is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.Maroti
open Equiv Subgroup Finset Diagonal
universe u v
variable {G : Type u} [Group G] [Finite G] {n r m : ℕ}

theorem three_lower (h : 5 ≤ m) : m ≤ 5*(Nat.card (Alt m)).factorization 3 := by
  have div := Nat.factorial_dvd_factorial (Nat.mul_div_le m 3)
  have v := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).mpr div 3
  rw [Nat.factorization_factorial_mul Nat.prime_three,← alt_order h,
    Nat.factorization_mul (by decide) Nat.card_pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2)] at v
  omega

theorem letters (h : 5 ≤ m) (d : (Nat.card (Alt m))^r ∣ n.factorial) :
    2*(r*m) ≤ 5*n := by
  have v := (Nat.factorization_le_iff_dvd (pow_ne_zero r Nat.card_pos.ne')
    (Nat.factorial_ne_zero _)).mpr d 3
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at v
  have upper := v.trans (Nat.factorization_factorial_le_div_pred Nat.prime_three n)
  have lower := Nat.mul_le_mul_left r (three_lower h)
  rw [mul_left_comm] at lower
  omega

omit [Finite G] in
theorem power_letters (D : ProductAction G n) (h : 5 ≤ D.m)
    (div : Nat.card G ∣ n.factorial) : 2*(D.r*D.m) ≤ 5*n := by
  apply letters h
  have e := card_dvd_of_injective D.power D.embed
  rw [Nat.card_fun,Nat.card_fin] at e
  exact e.trans div

end QIso.Factors.Maroti

