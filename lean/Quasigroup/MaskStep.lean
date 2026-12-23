import Quasigroup.Noise

/-! The two common-noise estimates used in the digit masking argument. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Prob
open QIso.Entropy.Law

variable {G Ω : Type*} [AddCommGroup G] [Fintype G] [Fintype Ω]

theorem through_noise (μ : Law Ω) (A B : Ω → G) (N : Prob G) :
    μ.ent (A-B) + N.entropy ≤
      (ofVar μ A + N).entropy + (ofVar μ B + N).entropy := by
  have h := μ.triangle N.draw A B (-N.val)
  rw [Law.neg, draw_ent, ← ent_of _ (minus A _), ← ent_of _ (minus B _),
    ← add_neg,← add_neg,← reflect_of,reflect_twice,realize_of] at h
  exact h

/-- A and B can be dependent. Each marginal must admit an independent
completion to N. The completions need not coexist on their joint law. -/
theorem mask_step (μ : Law Ω) (A B : Ω → G) {N : Prob G}
    (ha : ∃ R, ofVar μ A + R = N) (hb : ∃ R, ofVar μ B + R = N) :
    (ofVar μ (A-B) + N).entropy - N.entropy ≤ 3*N.increment := by
  obtain ⟨R,hR⟩ := ha
  obtain ⟨S,hS⟩ := hb
  let ν := N.draw
  let W := N.val
  let B' (x : Ω × Occupied N.p) := B x.1
  have h := through_noise (μ.prod ν) (plus A W) B' N
  have hB : ofVar (μ.prod ν) B' = ofVar μ B := of_eq.mpr fun f => μ.left_avg ν (f ∘ B)
  have he : plus A W - B' = plus (A-B) W := by
    funext w
    dsimp [plus,B']
    abel
  have hw : ofVar ν W = N := realize_of N
  rw [he,← ent_of _ (plus (A-B) W),← add_of,← add_of,hB,hw] at h
  have hA := noise (ofVar μ A + N + N) R
  have hC := noise (ofVar μ B + N) S
  rw [show ofVar μ A + N + N + R = N + N + N by
    calc
      _ = ofVar μ A + R + N + N := by ac_rfl
      _ = _ := by rw [hR]] at hA
  rw [add_right_comm,hS] at hC
  linarith [N.three,show N.increment = (N+N).entropy - N.entropy by rfl]

/-- The cost of adjoining the next masked digit is bounded before
applying the scalar. This is essential when the exponent is even. -/
theorem digit_gain (N R : Prob G) (n : ℕ) :
    (R + N.scale n + N.scale (n*2)).entropy - (R + N.scale n).entropy ≤
      4*N.increment := by
  rw [scale_mul]
  exact (R.diminishing (N.scale n) ((N.scale 2).scale n)).trans
    ((N.scaled_gain (N.scale 2) n).trans (by linarith [N.twice]))

def noise_sum (N : Prob G) (L : ℕ) := ∑ i ∈ range L, N.scale (2^i)

theorem noise_sum_succ (N : Prob G) (L : ℕ) :
    N.noise_sum (L+1) = N.noise_sum L + N.scale (2^L) := sum_range_succ _ L

theorem noise_sum_bound (N : Prob G) (L : ℕ) :
    (N.noise_sum (L+1)).entropy ≤ N.entropy + 4*L*N.increment := by
  induction L with
  | zero => simp [noise_sum]
  | succ l ih =>
    have h := N.digit_gain (N.noise_sum l) (2^l)
    rw [← pow_succ,← noise_sum_succ,← noise_sum_succ] at h
    push_cast
    linarith

theorem complete_copies {m k : ℕ} (h : k ≤ m) (X Y : Prob G) :
    ∃ R : Prob G, k • X + R = m • (X+Y) := by
  refine ⟨(m-k) • X + m • Y, ?_⟩
  rw [← add_assoc,← add_smul,Nat.add_sub_of_le h,smul_add]

end QIso.Entropy.Prob
