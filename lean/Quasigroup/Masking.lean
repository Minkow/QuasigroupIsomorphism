import Quasigroup.SelectorsLaw
import Quasigroup.Doubling

/-!
# Masking lemma for finite abelian groups (§6)

This proof starts from the input distribution and an exponent bound.
Its choice of optimizer, powers of two, samples, coefficients, digits
and independent masks is internal. It imposes no independence on the
coefficient bits. The local partial-sum case requires separate work.
-/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law Prob

variable {G Ω : Type*} [Fintype G] [AddCommGroup G] [Fintype Ω]
  {t P : ℕ} [NeZero P]

def Prob.cost (Y : Prob G) (J : AddSubgroup G) :=
  (Y + flat J).entropy - Y.entropy

theorem Prob.cost_nonneg (Y : Prob G) (J : AddSubgroup G) : 0 ≤ Y.cost J :=
  sub_nonneg.mpr (Y.noise _)

namespace Mask

/-- After conditioning on the whole sample of pairs, the fresh letter and
all coefficients are still independent. Conditioning on only the differences
is unnecessary for this direction. -/
theorem fixed_sample (hP : ∀ x : G, P • x = 0) (μ : Law Ω) (Y : Ω → G)
    (L : ℕ) (hL : P ≤ 2^(L+1)) (w : Samples Ω t) :
    (μ.prod (uniform (Coeff t P))).ent
      (fun u => digitMap (L+1) (digit Y L (w,u))) =
      (ofVar μ Y + flat (span Y w)).entropy := by
  rw [span,← coeffs hP,add_of,ent_of]
  exact congrArg (μ.prod (uniform (Coeff t P))).ent (funext fun u => decode_trial Y L hL (w,u))

theorem raw (hP : ∀ x : G, P • x = 0) (μ : Law Ω) (Y : Ω → G)
    (L : ℕ) (hL : P ≤ 2^(L+1)) (m : ℕ) (hm : t+1 ≤ m) (Z : Prob G) :
    let R := m • (ofVar μ Y + Z)
    (samples μ t).avg (fun w => (ofVar μ Y + flat (span Y w)).entropy) ≤
      R.entropy + (3*(L+1:ℝ) + 4*L) * R.increment := by
  intro R
  have hd (i : Fin (L+1)) :
      (ofVar (trials μ t P) (fun w => digit Y L w i) + R).entropy -
      R.entropy ≤ 3*R.increment := by
    apply mask_step (trials μ t P) (first Y i.val) (base Y)
    · rw [first_law]
      exact complete_copies (by split <;> omega) _ _
    · rw [base_law]
      exact complete_copies (by omega) _ _
  have h := (trials μ t P).all_digits R L (digit Y L) hd
  have he := (samples μ t).entropy_mixture (μ.prod (uniform (Coeff t P)))
    (fun w => digitMap (L+1) (digit Y L w))
  simp_rw [fixed_sample hP μ Y L hL] at he
  exact he.trans h

theorem optimal {Y Z : Prob G} {ν : Law Ω} {X : Ω → G}
    (hP : ∀ x : G, P • x = 0) (L : ℕ) (hL : P ≤ 2^(L+1)) (ht : 0 < t)
    (o : Optimal Y Z ν X (penaltySize t)⁻¹) :
    (samples Y.draw t).avg (fun w => Y.cost (span Y.val w)) ≤
      (penaltySize t + 1 + 14*(L+1:ℝ))*Y.gap Z := by
  obtain ⟨hb,hi⟩ := rounds_budget t ht
  have h := raw hP Y.draw Y.val L hL (2^rounds t) (rounds_range t).1 Z
  dsimp only at h
  rw [realize_of] at h
  obtain ⟨ha,hinc⟩ := o.noise_estimates hb (rounds t) hi
  have h₁ := mul_le_mul_of_nonneg_left hinc
    (show (0:ℝ) ≤ 3*(L+1:ℝ)+4*L by positivity)
  simp only [Prob.cost,avg_sub,avg_const]
  linarith [Y.center_gap Z,Y.gap_nonneg Z]

end Mask

/-- Full-group version of the masking estimate, including support
restriction, the signed penalty and sampling of actual differences. -/
theorem masking (ν : Law Ω) (X : Ω → G) (hP : ∀ x : G, P • x = 0)
    (L : ℕ) (hLp : 0 < L) (hL : P ≤ 2^L) (ht : 0 < t) :
    ∃ (Y : Prob G) (k : ℝ), Y.p ∈ face (Set.range X) ∧ 0 ≤ k ∧
      k + Y.distance (ofVar ν X) / penaltySize t ≤
        (1 + 2 / penaltySize t)*ν.dR ν X X ∧
      Y.distance Y ≤ 2*k ∧
      (Mask.samples Y.draw t).avg (fun w => Y.cost (Mask.span Y.val w)) ≤
        (penaltySize t + 1 + 14*L)*k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hLp.ne'
  obtain ⟨Y,Z,o⟩ := optimal_exists ν X (penaltySize t)⁻¹
  have hb := (rounds_budget _ ht).1
  refine ⟨Y,Y.gap Z,o.left,Y.gap_nonneg Z,?_,Y.self_le Z,?_⟩
  · have hf := o.first (by positivity)
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm _ (penaltySize t)⁻¹]
    exact hf
  · simpa only [Nat.cast_succ] using Mask.optimal hP i hL ht o

end QIso.Entropy
