import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The strict comparison with the next rank permits flooring the
parameter. The final loss has no additive constant. -/
set_option autoImplicit false
namespace QIso.SmallIndex
variable {n q h : ℕ} {b : ℝ}

theorem support_numbers (base : 1 < q) (pos : 0 < h) (nonneg : 0 ≤ b)
    (large : 200*(1+b) ≤ n) (idx : Real.logb q h ≤ b*n) :
    8*⌊7*b⌋₊ < n/3 ∧ h^2 < q^(n/3*(⌊7*b⌋₊+1)) ∧ (24*⌊7*b⌋₊ : ℕ) ≤ 168*b := by
  have t : 14 ≤ n := by
    have : (14 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have a : (2:ℝ)*n ≤ 7*(↑(n/3 : ℕ) : ℝ) := by
    exact_mod_cast (show 2*n ≤ 7*(n/3) by omega)
  have m : (0:ℝ) < ↑(n/3 : ℕ) := by exact_mod_cast (show 0 < n/3 by omega)
  have f := Nat.floor_le (show 0 ≤ 7*b by positivity)
  refine ⟨?_,?_,?_⟩
  · have g : (8:ℝ)*⌊7*b⌋₊ < ↑(n/3 : ℕ) := by linarith
    exact_mod_cast g
  · have d : (1:ℝ) < q := by exact_mod_cast base
    have e : (h:ℝ)^2 < (q:ℝ)^(n/3*(⌊7*b⌋₊+1)) := by
      apply (Real.logb_lt_logb_iff d (by positivity) (by positivity)).mp
      rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one d,mul_one]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left a nonneg,
        mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (7*b)) m]
    exact_mod_cast e
  push_cast
  linarith

end QIso.SmallIndex
