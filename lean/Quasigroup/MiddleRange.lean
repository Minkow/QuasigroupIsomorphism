import Quasigroup.MiddleConditions
import Quasigroup.ThinningWalk

/-! Replace the initial real codensity threshold by an integer inequality. After a restart, the same strict codensity test holds by set inclusion. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast Energy
variable {η ζ : ℝ} {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset X} (h : Conditions W g d η)

def Band (A : Finset X) (W g d : ℕ) (η : ℝ) :=
  (2:ℝ)^(η*d) ≤ num A ∧ 2^level W g 13*A.card < Fintype.card X

omit [DecidableEq X] [AddCommGroup X] [Fintype X] in
theorem live (v : (2:ℝ)^(η*d) ≤ num A) : A.Nonempty :=
  num_pos.mp (lt_of_lt_of_le (by positivity) v)

include h in
omit [DecidableEq X] in
theorem band (a : Thinning.Middle η d A) : Band A W g d η := by
  have y : 20*(level W g 13:ℝ) ≤ level W g 15 := by
    exact_mod_cast h.capacity (by decide : 13 < 15) (by decide : 20 ≤ 1048576)
  have z : 0 < (level W g 13:ℝ) := Nat.cast_pos.mpr (h.pos _)
  have v : (level W g 13:ℝ) < Thinning.loss A := by linarith [h.room,a.2]
  have t := Thinning.deficit A (live A a.1)
  rw [Thinning.mass,div_mul_eq_mul_div,div_eq_iff
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul] at t
  have u := (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) v)
    (num_pos.mpr (live A a.1))).trans_eq t
  rw [Real.rpow_natCast,mul_comm,num] at u
  exact ⟨a.1,by exact_mod_cast u⟩

omit [AddCommGroup X] [DecidableEq X] in
theorem shrink (u : Band A W g d η) (f : B ⊆ A) (v : (2:ℝ)^(η*d) ≤ num B) :
    Band B W g d η :=
  ⟨v,(Nat.mul_le_mul_left _ (card_le_card f)).trans_lt u.2⟩

include h in
omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
theorem ceiling (v : (2:ℝ)^(η*d) ≤ num A) : 2^d ≤ A.card^W := by
  have e : (d:ℝ) ≤ η*d*W := by
    linarith [mul_le_mul_of_nonneg_right h.inverse (Nat.cast_nonneg (α := ℝ) d)]
  have u := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) e)
  rw [Real.rpow_natCast,Real.rpow_mul_natCast (by norm_num)] at u
  have a := u.trans (pow_le_pow_left₀ (by positivity) v W)
  unfold num at a
  exact_mod_cast a

end QIso.Middle

