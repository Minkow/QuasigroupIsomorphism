import Quasigroup.LatinTotal
import Quasigroup.FollowBound

/-! Even after role changes, the entire multiplicity of queries fits the unused factor in the outer tree estimate. No change to the exponent or its constant is needed. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue Geometry.ZScale Agenda
variable {n z : ℕ} (P Q : Table (Fin n)) (a : Fin n × Fin n)
namespace Mode
variable (m : Mode) {ε : ℝ} (hp : 0 < ε) (he : ε ≤ 1/15)
  (h : Ready n (exponent n ε))

theorem poly (j : Ready n z) : (m.calls n:ℝ) ≤
    (2:ℝ)^((coeff:ℝ)*(Real.logb 2 n)^2/(z:ℝ)) := by
  have p : (0:ℝ) < z := by exact_mod_cast j.largeZ.pos
  have hz : (z:ℝ) ≤ Real.logb 2 n := by
    have w : 1 ≤ (z:ℝ) := by exact_mod_cast j.largeZ.pos
    simpa only [pow_one] using
      (pow_le_pow_right₀ w (by decide : 1 ≤ 15)).trans j.fit
  have hn : (2:ℝ) ≤ n := by exact_mod_cast j.lowerN
  have o : (m.options:ℝ) ≤ (n:ℝ)^3 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn 3)
    cases m <;> norm_num [options]
  have d := Entropy.Window.lg_ge j.lowerN
  have v : 5*Real.logb 2 n ≤ (coeff:ℝ)*(Real.logb 2 n)^2/(z:ℝ) := by
    rw [le_div_iff₀ p,mul_assoc]
    have aa : (5:ℝ) ≤ coeff := by norm_num [coeff]
    rw [pow_two]
    gcongr
  calc
    _ = (m.options:ℝ) * (n:ℝ)^2 := by simp only [calls,Nat.cast_mul,Nat.cast_pow]
    _ ≤ (n:ℝ)^3 * (n:ℝ)^2 := by gcongr
    _ = (2:ℝ)^(5*Real.logb 2 n) := by
      rw [← pow_add,mul_comm,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (show 0 < (n:ℝ) by linarith)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) v

end Mode

end QIso.Latin

