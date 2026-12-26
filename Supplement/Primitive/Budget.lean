import Supplement.Primitive.Estimates

/-!
# Combining component estimates

When the degree of the component is below 25 we only use the
bound for two copies. Its extra factor of two pays for the
permutation when there are exactly two factors.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}

theorem pay_diagonal {b : ℝ} (large : 4 ≤ r) (t : 3 ≤ b) (d : r*b ≤ 2*lg n) :
    (r:ℝ)*(r-1)/2 + r*(b*b) ≤ budget n := by
  have p : (4:ℝ) ≤ r := by exact_mod_cast large
  have v := mul_self_le_mul_self (by positivity) d
  have u := mul_le_mul_of_nonneg_left (show 2 ≤ b*b by nlinarith)
    (by nlinarith : 0 ≤ (r:ℝ)*(r-4))
  have z := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) r)
  unfold budget
  linarith

theorem pay_six (l : 25 ≤ n) (d : 6^r ≤ n) :
    (r:ℝ)*(r-1)/2 + r*11 ≤ budget n := by
  have p := four_bits l
  unfold budget
  by_cases t : r ≤ 1
  · have u : (r:ℝ) ≤ 1 := by exact_mod_cast t
    nlinarith
  have y : (2:ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
  have m : (5:ℝ) ≤ 2*lg 6 := by
    have u := floor_bits (by decide : 2^5 ≤ (6:ℕ)^2)
    rw [lg_pow] at u
    norm_num at u
    exact u
  have e := power_cost (by decide : 0 < 6) d
  have v : 5*(r:ℝ) ≤ 2*lg n :=
    by linarith [mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α := ℝ) r)]
  nlinarith [mul_self_le_mul_self (by positivity) v]

def ComponentCost (d : ℕ) (b : ℝ) : Prop :=
  (25 ≤ d → b ≤ budget d) ∧ (d ≤ 24 → 1+2*b ≤ budget (d^2))

theorem pay_component {b : ℝ} {d : ℕ} (p : 0 < r) (l : 25 ≤ n) (h : 5 ≤ d)
    (w : d^r ≤ n) (e : r = 1 → d = n) (a : ComponentCost d b) :
    (r:ℝ)*(r-1)/2 + r*b ≤ budget n := by
  have u := one_bit (by omega : 2 ≤ d)
  have y := power_cost (by omega : 0 < d) w
  have q : 1 ≤ (r:ℝ) := by exact_mod_cast p
  have t := mul_self_le_mul_self (by nlinarith : 0 ≤ r*lg d) y
  have v : 1 ≤ lg d * lg d := by nlinarith
  unfold budget
  by_cases big : 25 ≤ d
  · have m := a.1 big
    unfold budget at m
    have s := mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α := ℝ) r)
    have z := mul_le_mul_of_nonneg_left v (by nlinarith : 0 ≤ (r:ℝ)*(r-1))
    linarith [show 0 ≤ (r:ℝ)*(r-1) by nlinarith]
  have q₂ : (2:ℝ) ≤ r := by
    have k : r ≠ 1 := fun c => big ((e c).symm ▸ l)
    exact_mod_cast (by omega : 2 ≤ r)
  have m := a.2 (by omega)
  rw [budget,lg_pow,Nat.cast_ofNat] at m
  have s := mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α := ℝ) r)
  have z := mul_le_mul_of_nonneg_left v (by nlinarith : 0 ≤ (r:ℝ)*(r-2))
  linarith [show 0 ≤ (r:ℝ)*(r-2) by nlinarith]

end QIso.Supplement.Primitive
