import Quasigroup.ZDensity

/-!
# Paying for a fixed polynomial at every positive order

For the finite initial range we use the inequality
k d ≤ k³ + d^(2-ε). Its coefficient of d^(2-ε) is independent of k.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Ranking
variable {d ε : ℝ} {n : ℕ}

theorem exponent_slack (k : ℕ) (he : ε ≤ 1/2) (hd : 1 ≤ d) :
    d * k ≤ (k : ℝ)^3 + d^(2-ε) := by
  have p : 0 < d := lt_of_lt_of_le zero_lt_one hd
  rcases le_total d ((k : ℝ)^2) with h|h
  · have a : d * k ≤ (k : ℝ)^3 :=
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (pow_succ _ 2).symm
    exact a.trans (le_add_of_nonneg_right (Real.rpow_nonneg p.le _))
  have b := Real.le_sqrt (Nat.cast_nonneg k) p.le |>.mpr h
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  refine (mul_le_mul_of_nonneg_left b p.le).trans ?_
  rw [mul_comm,Real.sqrt_eq_rpow,←Real.rpow_add_one p.ne']
  exact Real.rpow_le_rpow_of_exponent_le hd (by linarith)

theorem polynomial (k : ℕ) (hn : 0 < n) (he : ε ≤ 1/2) :
    (n:ℝ)^k ≤ (2:ℝ)^(k^3) * (2:ℝ)^((Real.logb 2 n)^(2-ε)) := by
  have u : Real.logb 2 n * k ≤ (k : ℝ)^3 + (Real.logb 2 n)^(2-ε) := by
    rcases lt_or_ge n 2 with a|a
    · rw [show n = 1 by omega,Nat.cast_one,Real.logb_one,zero_mul]
      positivity
    exact exponent_slack k he (Entropy.Window.lg_ge a)
  rw [←Real.rpow_natCast,←Real.rpow_natCast (2:ℝ),Nat.cast_pow,←Real.rpow_add (by norm_num)]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) u)
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hn)]

end QIso.Supplement.Ranking
