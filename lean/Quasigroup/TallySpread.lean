import Quasigroup.TallyCompact
import Quasigroup.TallyHeadroom

/-! One global local upper bound includes both compressions and all changes of the role order. The second compression is overcharged at every vertex. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Follow.Tally
open Geometry.ZScale Agenda
variable {n z : ℕ} (j : Ready n z)
open Latin
def rate (n z : ℕ) := allowance n z + overhead n + overhead n
def spread (n z : ℕ) := rate n z*(6*n^2)
include j

theorem rate_le : rate n z ≤ allowance n z*n^22 := by
  have pos := Nat.le_trans (by decide : 1 ≤ 2) j.lowerN
  have x : 1 ≤ allowance n z := by unfold allowance; omega
  have a : allowance n z ≤ allowance n z*n^20 :=
    Nat.le_mul_of_pos_right _ (pow_pos pos _)
  have p := (overhead_bound j.lowerN).trans (Nat.le_mul_of_pos_left (n^20) x)
  have m : 3 ≤ n^2 := (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left j.lowerN 2)
  calc
    _ ≤ allowance n z*n^20*3 := by unfold rate; omega
    _ ≤ allowance n z*n^20*n^2 := Nat.mul_le_mul_left _ m
    _ = _ := by rw [mul_assoc,← pow_add]

theorem spread_le : spread n z ≤ n^(2*z^12) := by
  have pos := Nat.le_trans (by decide : 1 ≤ 2) j.lowerN
  have six : 6 ≤ n^3 := (show 6 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left j.lowerN _)
  have big : 22+(3+2) ≤ z^6 := (show 22+(3+2) ≤ 10^36 by decide).trans
    (j.largeZ.trans (Nat.le_self_pow (by decide) _))
  apply (Nat.mul_le_mul (rate_le j) (Nat.mul_le_mul_right (n^2) six)).trans
  rw [mul_assoc,← pow_add,← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos big)).trans (multiplicity j)

theorem spare : (spread n z:ℝ) ≤ (2:ℝ)^((Real.logb 2 n)^2/(z:ℝ)^2) :=
  le_trans (by exact_mod_cast spread_le j) (leading j)

theorem reserve : (spread n z:ℝ) ≤ (2:ℝ)^((coeff:ℝ)*(Real.logb 2 n)^2/(z:ℝ)) := by
  have p : 1 ≤ (z:ℝ) := by exact_mod_cast j.largeZ.pos
  have c : 1 ≤ (coeff:ℝ) := by norm_num [coeff]
  apply (spare j).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact div_le_div₀ (by positivity) (le_mul_of_one_le_left (sq_nonneg _) c)
    (by linarith) (by nlinarith)

end QIso.Follow.Tally

