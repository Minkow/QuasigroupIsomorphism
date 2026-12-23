import Quasigroup.Budget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Choosing one exponent for all calls (§§9, 13–14)

All coefficient and degree bounds must be given *before* selecting h.
No estimate for a fixed z is used at a growing argument. The last two
lemmas track repeated growth of the logarithm of the position count.
-/
noncomputable section
set_option autoImplicit false
open Filter
namespace QIso.Budget

variable {σ ε c d z : ℝ}

/-- The reciprocal exponent can be required to satisfy any given absolute bound. -/
theorem choose_exponent (hσ : 0 < σ) (D : ℕ) :
    ∃ h : ℕ, 0 < h ∧ (h : ℝ)⁻¹ < σ / (4 * (D + 1 : ℝ)) := by
  obtain ⟨h, hh⟩ := exists_nat_gt ((4 * (D + 1 : ℝ)) / σ)
  have hh' : 0 < (h : ℝ) := lt_trans (by positivity) hh
  refine ⟨h, by exact_mod_cast hh', ?_⟩
  rw [inv_eq_one_div, div_lt_div_iff₀ hh' (by positivity)]
  linarith [(div_lt_iff₀ hσ).mp hh]

theorem bits_dominated (he : 0 < ε) :
    ∀ᶠ d : ℝ in atTop, 1 + Real.logb 2 d ≤ d^ε := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [(isLittleO_log_rpow_atTop he).bound (show 0 < Real.log 2/2 by positivity),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with d hb hp hd
  have hd' : 0 ≤ d := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hd),
    abs_of_nonneg (Real.rpow_nonneg hd' ε)] at hb
  have h : Real.logb 2 d ≤ d^ε / 2 := by
    rw [Real.logb, div_le_iff₀ h2]
    linarith
  linarith

/-- Envelopes with arbitrary fixed coefficient. Individual polynomials can
be bounded by these envelopes using absolute sums of coefficients. -/
theorem uniform (D : ℕ) (c : ℝ) (he : 0 < ε)
    (hε : ε < σ / (4 * (D + 1 : ℝ))) :
    ∀ᶠ d : ℝ in atTop,
      c * (⌊d^ε⌋₊ : ℝ)^D * (1 + Real.logb 2 d)^D ≤ d^(σ/2) := by
  filter_upwards [bits_dominated he, (tendsto_rpow_atTop he).eventually
    (eventually_ge_atTop c), eventually_ge_atTop 1] with d hb hc hd
  have hd' : 0 < d := by linarith
  have hm := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hd
  have ha := (lt_div_iff₀ (by positivity)).mp hε
  calc
    _ ≤ d^ε * (d^ε)^D * (d^ε)^D := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hb D) (by positivity) (by positivity)
      exact mul_le_mul hc (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) D)
        (by positivity) (by positivity)
    _ = d^(ε + ε * D + ε * D) := by
      rw [Real.rpow_add hd', Real.rpow_add hd', Real.rpow_mul_natCast hd'.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd (by linarith)

/-- For a genuinely finite list, the bound holds at the same threshold. -/
theorem uniform_list {ι : Type*} (S : Finset ι) (D : ι → ℕ) (a : ι → ℝ)
    (he : 0 < ε) (hε : ∀ i ∈ S, ε < σ / (4 * (D i + 1 : ℝ))) :
    ∀ᶠ d : ℝ in atTop, ∀ i ∈ S,
      a i * (⌊d^ε⌋₊ : ℝ)^(D i) * (1 + Real.logb 2 d)^(D i) ≤ d^(σ/2) := by
  apply (eventually_all_finite (p := fun i (d : ℝ) =>
    a i * (⌊d^ε⌋₊ : ℝ)^(D i) * (1 + Real.logb 2 d)^(D i) ≤ d^(σ/2)) S.finite_toSet).mpr
  exact fun i hi => uniform (D i) (a i) he (hε i hi)

/-- A z-polynomial times d on the log scale fits in the local budget. -/
theorem node_overhead {B : ℝ} (hσ : σ ≤ 1) (hd : 1 ≤ d)
    (hB : B ≤ d^(σ/2)) (hz : 0 < z) (hz' : z ≤ d^(σ/2)) :
    B*d ≤ d^2/z := by
  have hd' : 0 < d := by linarith
  rw [le_div_iff₀ hz, mul_right_comm]
  have h : B*z ≤ d := calc
    _ ≤ d^(σ/2) * d^(σ/2) := mul_le_mul hB hz' hz.le (by positivity)
    _ = d^σ := by rw [← Real.rpow_add hd']; congr 1; ring
    _ ≤ d := by simpa using Real.rpow_le_rpow_of_exponent_le hd hσ
  exact (mul_le_mul_of_nonneg_right h hd'.le).trans_eq (sq d).symm

/-- Stronger slack for the pullback into the complete-array solver. -/
theorem pullback_saving (hd : 1 ≤ d) (hz : 0 < z) (hz' : z ≤ d^(σ/4)) :
    d^((2:ℝ)-σ)*z^3 ≤ d^2/d^(σ/4) := by
  have hd' : 0 < d := by linarith
  calc
    _ ≤ d^((2:ℝ)-σ)*(d^(σ/4))^3 := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hd'.le, ← Real.rpow_add hd',
        ← Real.rpow_natCast, ← Real.rpow_sub hd']
      congr 1
      norm_num
      ring


/-- One removal step, with E an upper bound on the sum of the primary
exponents. The empty position set is allowed. -/
theorem layer_size {m n E : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hE : 0 ≤ E)
    (step : n ≤ m + m^8*E) :
    Real.logb 2 (1+n) ≤ 8 * Real.logb 2 (1+m) + Real.logb 2 (1+E) := by
  have h₁ := le_self_pow₀ (show 1 ≤ 1+m by linarith) (by decide : 8 ≠ 0)
  have h₂ := pow_le_pow_left₀ hm (show m ≤ 1+m by linarith) 8
  have hb : 1 + n ≤ (1+m)^8 * (1+E) := by
    linarith [mul_le_mul_of_nonneg_right h₂ hE]
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hb
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h
  norm_num at h
  exact h

/-- There are t steps, but their additive error is measured in the
original degree, never in the new degree. -/
theorem layers (t : ℕ) (m : ℕ → ℝ) (E B : ℝ)
    (hB : 0 ≤ B) (hm : ∀ i, 0 ≤ m i) (hE : 0 ≤ E)
    (expense : Real.logb 2 (1+E) ≤ B) (start : Real.logb 2 (1+m 0) ≤ B)
    (step : ∀ i < t, m (i+1) ≤ m i + m i^8*E) :
    Real.logb 2 (1+m t) ≤ 9^t * B := by
  induction t with
  | zero => simpa using start
  | succ i ih =>
    have hh := ih (fun j hj => step j (by omega))
    have few := layer_size (hm i) (hm (i+1)) hE (step i (by omega))
    have ha : 1 ≤ (9:ℝ)^i := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right ha hB]

theorem logarithmic_layers (t C : ℕ) (hz : 0 < z)
    (h : (t:ℝ) ≤ C * Real.logb 2 z) :
    (9:ℝ)^t ≤ z^(4*C) := by
  calc
    _ ≤ ((2:ℝ)^4)^t := by gcongr; norm_num
    _ = (2:ℝ)^(4*(t:ℝ)) := by rw [← pow_mul, ← Real.rpow_natCast]; norm_num
    _ ≤ (2:ℝ)^(Real.logb 2 z * ((4*C:ℕ):ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    _ = _ := by rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_logb
      (by norm_num) (by norm_num) hz]

end QIso.Budget
