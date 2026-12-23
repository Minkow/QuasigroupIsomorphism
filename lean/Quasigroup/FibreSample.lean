import Quasigroup.FibreChart

/-! Selecting one good fibre is enough, even for very unequal fibres. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy
open Law Prob
variable {Ω G I J : Type*} [AddCommGroup G] [Fintype G]

theorem Prob.to_flat (P Q : Prob G) (D : AddSubgroup G) :
    Q.distance (flat D) ≤ P.gap Q + P.distance (flat D) := by
  have e : Q.reflect.distance (flat D) = Q.distance (flat D) := by
    simp only [distance,flat_reflect,reflect_entropy]
    rw [← flat_reflect D,← reflect_add,reflect_entropy,flat_reflect]
  have k : P.distance Q.reflect = P.gap Q := by
    rw [distance,reflect_twice,reflect_entropy,gap]
  have t := Prob.triangle Q.reflect (flat D) P
  rw [e,symmetric Q.reflect P,k] at t
  exact t

namespace FibreChart
variable [Fintype Ω] (C : FibreChart Ω G I J) (μ : Law Ω) {P : ℕ} [NeZero P]

theorem good_fibre :
    ∃ a, μ.avg (fun b => (C.fibre μ a).gap (C.fibre μ b)) ≤ C.drop μ ∧
      (C.fibre μ a).distance (C.fibre μ a) ≤ 2*C.drop μ := by
  obtain ⟨a,ha⟩ := μ.avg_witness (fun a => μ.avg (fun b =>
    (C.fibre μ a).gap (C.fibre μ b)))
  have h := ha.trans (C.gap_bound μ)
  refine ⟨a,h,?_⟩
  obtain ⟨b,hb⟩ := μ.avg_witness (fun b => (C.fibre μ a).gap (C.fibre μ b))
  exact ((C.fibre μ a).self_le (C.fibre μ b)).trans
    (mul_le_mul_of_nonneg_left (hb.trans h) (by norm_num))

theorem compare_flat (a : Ω) (D : AddSubgroup G) :
    C.score μ D - μ.cond C.value C.label ≤
      2*(μ.avg (fun b => (C.fibre μ a).gap (C.fibre μ b)) +
        (C.fibre μ a).distance (flat D)) := by
  have h := μ.avg_mono fun b => mul_le_mul_of_nonneg_left
    ((C.fibre μ a).to_flat (C.fibre μ b) D) (by norm_num : (0:ℝ) ≤ 2)
  rwa [average_cost, avg_mul, avg_add, avg_const] at h

theorem fibre_sample (hP : ∀ x : G, P • x = 0)
    (L : ℕ) (hLp : 0 < L) (hL : P ≤ 2^L)
    (n : ℝ) (hn : 1 ≤ n) (hs : Real.logb 2 (Fintype.card G) ≤ n) :
    ∃ D : AddSubgroup G, C.score μ D - μ.cond C.value C.label ≤
      1026*((L:ℝ) + Real.logb 2 (n+2))*C.drop μ := by
  obtain ⟨a,ha,hd⟩ := C.good_fibre μ
  obtain ⟨D,hD⟩ := sampling (μ.given C.label a) (fun w => C.value w.val)
    hP L hLp hL n hn hs
  rw [← distance_of] at hD
  change (C.fibre μ a).distance (flat D) ≤
    256*((L:ℝ)+Real.logb 2 (n+2))*(C.fibre μ a).distance (C.fibre μ a) at hD
  have hc : 1 ≤ (L:ℝ) + Real.logb 2 (n+2) := by
    linarith [sample_log hn, Nat.cast_nonneg (α := ℝ) L]
  have hd' := hD.trans (mul_le_mul_of_nonneg_left hd (by linarith))
  refine ⟨D,(C.compare_flat μ a D).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right hc (C.drop_nonneg μ)]

theorem contract_top (hP : ∀ x : G, P • x = 0)
    (L : ℕ) (hLp : 0 < L) (hL : P ≤ 2^L)
    (n : ℝ) (hn : 1 ≤ n) (hs : Real.logb 2 (Fintype.card G) ≤ n)
    (opt : ∀ D, C.score μ ⊤ ≤ C.score μ D) :
    C.loss μ ⊤ ≤ 1026*((L:ℝ) + Real.logb 2 (n+2))*C.drop μ := by
  obtain ⟨D,hD⟩ := C.fibre_sample μ hP L hLp hL n hn hs
  have h := opt D
  rw [score_top] at h
  rw [loss_top]
  exact (sub_le_sub_right h _).trans hD

end FibreChart
end QIso.Entropy
