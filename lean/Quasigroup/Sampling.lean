import Quasigroup.Collision

/-! Finite-group sampling (§6). Keeping the shared penalty budget until
the last step improves the coefficient in the displayed estimate to 256. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law Prob

theorem sample_parameters (n : ℝ) (hn : 1 ≤ n) :
    let t := ⌈256*n⌉₊
    0 < t ∧ 256*n ≤ (t:ℝ) ∧
    20 ≤ penaltySize t ∧ penaltySize t ≤ 20*(11+Real.logb 2 (n+2)) := by
  intro t
  have ht : 0 < t := Nat.ceil_pos.mpr (by linarith)
  have he : (t:ℝ) < 256*n+1 := Nat.ceil_lt_add_one (by linarith)
  let x := 4*(t:ℝ)+4
  have hx : 1 < x := by unfold x; linarith [(Nat.cast_nonneg (α:=ℝ) t)]
  have hl := Real.logb_pos (by norm_num : (1:ℝ)<2) hx
  have h1 : (1:ℝ) ≤ ⌈Real.logb 2 x⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr hl
  have h2 := Nat.ceil_lt_add_one hl.le
  have h3 := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (show 0 < x by linarith)
    (show x ≤ 2^10*(n+2) by unfold x; linarith)
  rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h3
  push_cast at h3
  refine ⟨ht,Nat.le_ceil _,?_,?_⟩
  · change 20 ≤ 20*(⌈Real.logb 2 x⌉₊ : ℝ)
    linarith
  · change 20*(⌈Real.logb 2 x⌉₊ : ℝ) ≤ _
    linarith

theorem sample_log {n : ℝ} (hn : 1 ≤ n) : 3/2 ≤ Real.logb 2 (n+2) := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show (0:ℝ)<2^3 by norm_num) (show (2:ℝ)^3 ≤ (n+2)^2 by nlinarith)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

/-- The coefficient C pays for *both* terms in the same penalty inequality. -/
theorem sample_arithmetic {b L r D k δ : ℝ} (hb : 20 ≤ b)
    (hb' : b ≤ 20*(11+r)) (hr : 3/2 ≤ r) (hL : 1 ≤ L)
    (hD : 0 ≤ D) (hd : 0 ≤ δ)
    (opt : k + δ/b ≤ (1+2/b)*D) :
    δ + 2*((b+1+14*L)*k) + 4*k ≤ 256*(L+r)*D := by
  let C := 2*(b+1+14*L)+4
  have hp : 0 < b := by linarith
  have hC : b ≤ C := by unfold C; linarith
  have h₁ : δ ≤ C*(δ/b) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right hC hd]
  have h₂ : 1+2/b ≤ 11/10 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hp]
    linarith
  have h₃ : C*(11/10) ≤ 256*(L+r) := by unfold C; linarith
  calc
    _ ≤ C*(k + δ/b) := by
      have e : δ+2*((b+1+14*L)*k)+4*k = C*k+δ := by unfold C; ring
      rw [e,mul_add]
      exact add_le_add le_rfl h₁
    _ ≤ C*((11/10)*D) := mul_le_mul_of_nonneg_left
      (opt.trans (mul_le_mul_of_nonneg_right h₂ hD)) (hp.le.trans hC)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₃ hD

variable {G Ω : Type*} [Fintype G] [AddCommGroup G] [Fintype Ω] {P : ℕ} [NeZero P]

theorem sampling (ν : Law Ω) (X : Ω → G) (hP : ∀ x : G, P • x = 0)
    (L : ℕ) (hLp : 0 < L) (hL : P ≤ 2^L) (n : ℝ) (hn : 1 ≤ n)
    (hsize : Real.logb 2 (Fintype.card G) ≤ n) :
    ∃ J : AddSubgroup G, (ofVar ν X).distance (flat J) ≤
      256*((L:ℝ) + Real.logb 2 (n+2))*ν.dR ν X X := by
  obtain ⟨ht,hceil,hb,hb'⟩ := sample_parameters n hn
  obtain ⟨Y,k,_,_,opt,hd,havg⟩ := masking ν X hP L hLp hL ht
  obtain ⟨J,miss,cost⟩ := Mask.joint_sample Y hsize hceil havg
  have h := Y.sample_distance J miss hd
  have h₁ := sample_arithmetic hb hb' (sample_log hn) (show (1:ℝ) ≤ L by exact_mod_cast hLp)
    (ν.dR_nonneg ν X X) (Y.dist_nonneg (ofVar ν X)) opt
  refine ⟨J,?_⟩
  apply ((ofVar ν X).triangle (flat J) Y).trans
  rw [Prob.symmetric (ofVar ν X) Y]
  linarith

end QIso.Entropy
