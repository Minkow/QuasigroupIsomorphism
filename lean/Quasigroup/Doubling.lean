import Quasigroup.Alternating
import Quasigroup.Noise

/-! Balanced halves give the doubling recurrence. A linear induction
suffices and keeps the extra application for the noise increment explicit. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Prob
open Law
variable {G Λ : Type*} [Fintype G] [AddCommGroup G] [Fintype Λ]
  {P Q : Prob G} {τ : Law Λ} {N : Λ → G} {b : ℝ}

theorem balanced (P Q : Prob G) (m : ℕ) :
    P.row Q (m+m) (fun i => decide (m ≤ i)) = m • (P+Q) := by
  rw [row,sum_range_add]
  have h : ∑ i ∈ range m, (if decide (m ≤ i) then Q else P) = ∑ _i ∈ range m, P :=
    sum_congr rfl fun i hi => if_neg (by simp [mem_range.mp hi])
  rw [h]
  simp [smul_add]

theorem balanced_other (P Q : Prob G) (m : ℕ) :
    P.row Q (m+m) (fun i => !decide (m ≤ i)) = m • (P+Q) := by
  rw [add_comm P Q,← balanced Q P m]
  apply sum_congr rfl
  intro i _
  by_cases h : m ≤ i <;> simp [h]

theorem gap_nonneg (P Q : Prob G) : 0 ≤ P.gap Q := by
  unfold gap
  have h := Q.noise P
  rw [add_comm] at h
  linarith [P.noise Q]

theorem center_gap (P Q : Prob G) : P.center Q ≤ P.entropy + P.gap Q := by
  unfold center gap
  have h := Q.noise P
  rw [add_comm] at h
  linarith

theorem Optimal.double (o : Optimal P Q τ N b⁻¹) (hb : 0 < b) (m : ℕ) (hm : 0 < m) :
    ((m+m) • (P+Q)).entropy - (m • (P+Q)).entropy ≤
      P.gap Q + ((m • (P+Q)).entropy - P.center Q) / b := by
  have h := o.project (by positivity) (m+m) (by omega) (fun i => decide (m ≤ i))
  rw [balanced,balanced_other] at h
  unfold center at *
  rw [div_eq_mul_inv _ b]
  linarith

theorem Optimal.near (o : Optimal P Q τ N b⁻¹) (hb : 0 < b)
    (i : ℕ) (hi : 2*(i:ℝ)+1 ≤ b) :
    ((2^i : ℕ) • (P+Q)).entropy - P.center Q ≤ (2*(i:ℝ)+1)*P.gap Q := by
  induction i with
  | zero =>
    simp [gap,center]
  | succ i ih =>
    push_cast at hi ⊢
    have hi' : 2*(i:ℝ)+1 ≤ b := by linarith
    have h := ih hi'
    have h₁ := h.trans (mul_le_mul_of_nonneg_right hi' (P.gap_nonneg Q))
    have h₂ : (((2^i : ℕ) • (P+Q)).entropy - P.center Q)/b ≤ P.gap Q := by
      rw [div_le_iff₀ hb,mul_comm]
      exact h₁
    have h₃ := o.double hb (2^i) (by positivity)
    rw [pow_succ,mul_two]
    linarith

theorem Optimal.noise_estimates (o : Optimal P Q τ N b⁻¹) (hb : 0 < b)
    (i : ℕ) (hi : 2*(i:ℝ)+1 ≤ b) :
    ((2^i : ℕ) • (P+Q)).entropy ≤ P.center Q + b*P.gap Q ∧
    ((2^i : ℕ) • (P+Q)).increment ≤ 2*P.gap Q := by
  have h := (o.near hb i hi).trans (mul_le_mul_of_nonneg_right hi (P.gap_nonneg Q))
  refine ⟨by linarith,?_⟩
  have h₂ : (((2^i : ℕ) • (P+Q)).entropy - P.center Q)/b ≤ P.gap Q := by
    rw [div_le_iff₀ hb,mul_comm]
    exact h
  have h₃ := o.double hb (2^i) (by positivity)
  rw [increment,← add_smul]
  linarith

def rounds (t : ℕ) := ⌈Real.logb 2 ((t:ℝ)+1)⌉₊
def penaltySize (t : ℕ) : ℝ := 20*(⌈Real.logb 2 (4*(t:ℝ)+4)⌉₊ : ℝ)

theorem rounds_range (t : ℕ) : t+1 ≤ 2^(rounds t) ∧ 2^(rounds t) < 2*(t+1) := by
  have h1 : 0 < (t:ℝ)+1 := by positivity
  have h0 : 0 ≤ Real.logb 2 ((t:ℝ)+1) := Real.logb_nonneg (by norm_num) (by simp)
  have lo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (Nat.le_ceil (Real.logb 2 ((t:ℝ)+1)))
  have hi := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (Nat.ceil_lt_add_one h0)
  rw [Real.rpow_logb (by norm_num) (by norm_num) h1, Real.rpow_natCast] at lo
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num),Real.rpow_one,
    Real.rpow_logb (by norm_num) (by norm_num) h1,mul_comm] at hi
  unfold rounds
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

theorem rounds_budget (t : ℕ) (ht : 0 < t) :
    0 < penaltySize t ∧ 2*(rounds t:ℝ)+1 ≤ penaltySize t := by
  have h₁ : 0 < rounds t := Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) (by
    exact lt_add_of_pos_left _ (by exact_mod_cast ht)))
  have h₂ : rounds t ≤ ⌈Real.logb 2 (4*(t:ℝ)+4)⌉₊ :=
    Nat.ceil_le_ceil (Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by linarith [(Nat.cast_nonneg (α := ℝ) t)]))
  have h : (1:ℝ) ≤ rounds t := by exact_mod_cast h₁
  have h' : (rounds t:ℝ) ≤ ⌈Real.logb 2 (4*(t:ℝ)+4)⌉₊ := by exact_mod_cast h₂
  unfold penaltySize
  constructor <;> linarith

end QIso.Entropy.Prob
