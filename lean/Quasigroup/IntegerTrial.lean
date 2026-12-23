import Quasigroup.Adaptive

/-! Exact integer tests for choosing a trial and deciding when to stop.
Only the uniform-on-a-set search requires these tests. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem threshold (A : Setoid Ω) (m t : ℕ) (hm : 0 < m) :
    2*score A m ≤ t ↔
      ((Fintype.card Ω * m) ^ (Fintype.card Ω))^2 ≤
        2^(t*Fintype.card Ω) * (denom A)^2 := by
  have hn : (0:ℝ) < Fintype.card Ω := by positivity
  have hd : (0:ℝ) < denom A := Nat.cast_pos.mpr (denom_pos A)
  have hm' : (0:ℝ) < m := by positivity
  have hiff :
      (((Fintype.card Ω:ℝ) * m) ^ (Fintype.card Ω))^2 ≤
          2^(t*Fintype.card Ω) * (denom A:ℝ)^2 ↔
      ((Fintype.card Ω * m) ^ (Fintype.card Ω))^2 ≤
          2^(t*Fintype.card Ω) * (denom A)^2 := by exact_mod_cast Iff.rfl
  rw [← hiff]
  conv_rhs =>
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity)]
  simp only [Real.logb_pow,Real.logb_mul hn.ne' hm'.ne',Real.logb_self_eq_one
    (by norm_num : (1:ℝ)<2),Nat.cast_ofNat,Nat.cast_mul]
  have he := integer_score A m
  rw [Nat.cast_pow,Real.logb_pow] at he
  rw [← mul_le_mul_iff_right₀ hn]
  constructor <;> intro h <;> linarith

variable {G : Type*} [Fintype G] [AddCommGroup G] (X : Ω → G) (hx : Function.Injective X)
include hx

theorem trial_compare (U W : AddSubgroup G) :
    ((Law.uniform Ω).region X).score U ≤ ((Law.uniform Ω).region X).score W ↔
      (Nat.card U)^(Fintype.card Ω) * denom (label X W) ≤
      (Nat.card W)^(Fintype.card Ω) * denom (label X U) := by
  let μ := Law.uniform Ω
  change psi μ.p X (μ.ent X) U ≤ psi μ.p X (μ.ent X) W ↔ _
  unfold μ
  rw [← value_eq X hx,← value_eq X hx,value_counts,value_counts]
  exact compare _ _ _ _ Nat.card_pos Nat.card_pos

theorem trial_test (L : ℕ) (s : Law.State G) :
    (Law.uniform Ω).test X L s ↔
    (Law.uniform Ω).step X (s.2+L) s.1 = s.1 ∧
      ((Fintype.card Ω * Nat.card s.1)^(Fintype.card Ω))^2 ≤
        2^(s.2*Fintype.card Ω) * (denom (label X s.1))^2 := by
  let μ := Law.uniform Ω
  change (μ.step X (s.2+L) s.1 = s.1 ∧ 2*psi μ.p X (μ.ent X) s.1 ≤ s.2) ↔ _
  unfold μ
  rw [← value_eq X hx,value_counts,threshold _ _ _ Nat.card_pos]

end QIso.Entropy
