import Quasigroup.WindowInfo

/-!
# Local masking (§6)

The random span below is the span of formal differences. Its observed
quotient, including the size and noise identity, is treated separately.
The loss is computed *after* observing both the original and noisy laws.
-/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob Mask
variable {Ω G : Type*} [AddCommGroup G] [Fintype G] [Fintype Ω]
  (W : Window G) {P t m : ℕ} [NeZero P]

def cost (Y : Prob G) (D : AddSubgroup G) := W.H (Y + flat D) - W.H Y

theorem fixed_sample (hP : ∀ x : G, P • x = 0) (μ : Law Ω) (Y : Ω → G)
    (L : ℕ) (hL : P ≤ 2^(L+1)) (w : Samples Ω t) :
    (μ.prod (Law.uniform (Mask.Coeff t P))).ent
      (fun u => W.code (digit Y L (w,u))) =
      W.H (ofVar μ Y + flat (span Y w)) := by
  rw [span,← coeffs hP,add_of,H_of]
  exact congrArg (μ.prod (Law.uniform (Mask.Coeff t P))).ent
    (funext fun u => congrArg W.view (decode_trial Y L hL (w,u)))

theorem raw (hP : ∀ x : G, P • x = 0) (μ : Law Ω) (Y : Ω → G)
    (L : ℕ) (hL : P ≤ 2^(L+1)) (hm : t+1 ≤ m) (Z : Prob G) (hy : W.Fits Y 1)
    (hz : W.Short Z 1) (cap : 6*m*(L+1) ≤ W.radius) :
    let R := m • (ofVar μ Y + Z)
    (samples μ t).avg (fun w => W.H (ofVar μ Y + flat (span Y w))) ≤
      W.H R + (3*(L+1:ℝ) + 4*L) * W.increment R := by
  intro R
  have hy' := (W.fits_of μ Y 1).mpr hy
  have hr : W.Short R (m*2) := W.short_nsmul (W.short_add hy' hz) m
  let ν := trials μ t P
  have ha (i : ℕ) : W.Completes (ofVar ν (Mask.first Y i)) R (m*2) := by
    unfold ν R
    rw [first_law]
    exact W.copies hy' hz (by split <;> omega)
  have hb : W.Completes (ofVar ν (base Y)) R (m*2) := by
    unfold ν R
    rw [base_law]
    exact W.copies hy' hz (by omega)
  have cap' : 6*m ≤ W.radius := by rw [Nat.mul_succ] at cap; omega
  have hd (i : Fin (L+1)) :
      W.H (ofVar ν (fun w => digit Y L w i) + R) - W.H R ≤ 3*W.increment R :=
    W.mask_step ν _ _ hr (ha i.val) hb (by omega)
  have hv (a : Trial Ω t P) : W.bounded (digit Y L a) (m*2+m*2) := fun i =>
    (W.sub _ _).trans (Nat.add_le_add ((W.fits_of _ _ _).mp (ha i.val).1 a)
      ((W.fits_of _ _ _).mp hb.1 a))
  have h := W.all_digits ν R L (digit Y L) hv hr (by omega)
    (by convert cap using 1; ring) (by nlinarith) hd
  have he := (samples μ t).entropy_mixture (μ.prod (Law.uniform (Mask.Coeff t P)))
    (fun w => W.code (digit Y L w))
  simp_rw [W.fixed_sample hP μ Y L hL] at he
  exact he.trans h

theorem optimal {Y Z N : Prob G} (hP : ∀ x : G, P • x = 0)
    (L : ℕ) (hL : P ≤ 2^(L+1)) (ht : 0 < t) (hn : W.Short N 1)
    (o : W.Optimal Y Z N (penaltySize t)⁻¹)
    (cap : 12*(t+1)*(L+1) ≤ W.radius) :
    (samples Y.draw t).avg (fun w => W.cost Y (span Y.val w)) ≤
      (penaltySize t + 1 + 14*(L+1:ℝ))*W.gap Y Z := by
  obtain ⟨hb,hi⟩ := rounds_budget t ht
  obtain ⟨hy,hz⟩ := W.optimal_short o hn
  have hi' := (rounds_range t).2
  have cap' : 12*(t+1) ≤ W.radius := by rw [Nat.mul_succ] at cap; omega
  have h := W.raw hP Y.draw Y.val L hL (rounds_range t).1 Z hy hz
    ((Nat.mul_le_mul_right _ (by omega : 6*2^rounds t ≤ 12*(t+1))).trans cap)
  dsimp only at h
  rw [realize_of] at h
  obtain ⟨ha,hinc⟩ := W.noise_estimates o hb hn (rounds t) hi (by omega)
  have h₁ := mul_le_mul_of_nonneg_left hinc
    (show (0:ℝ) ≤ 3*(L+1:ℝ)+4*L by positivity)
  have hc : W.mid Y Z ≤ W.H Y + W.gap Y Z := by
    have e := W.noise hz hy (by omega) (by omega)
    rw [add_comm] at e
    unfold mid Window.gap
    linarith
  simp only [Window.cost,avg_sub,avg_const]
  linarith [W.gap_nonneg hy hz (by omega) (by omega)]

theorem masking (N : Prob G) (hn : W.Short N 1)
    (hP : ∀ x : G, P • x = 0) (L : ℕ) (hLp : 0 < L) (hL : P ≤ 2^L) (ht : 0 < t)
    (cap : 12*(t+1)*L ≤ W.radius) :
    ∃ (Y : Prob G) (k : ℝ), fromFace N Y ∧ W.Short Y 1 ∧ 0 ≤ k ∧
      k + W.distance Y N / penaltySize t ≤
        (1 + 2 / penaltySize t)*W.distance N N ∧
      W.distance Y Y ≤ 2*k ∧
      (Mask.samples Y.draw t).avg (fun w => W.cost Y (Mask.span Y.val w)) ≤
        (penaltySize t + 1 + 14*L)*k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hLp.ne'
  have h1 : 2 ≤ W.radius := by rw [Nat.mul_succ] at cap; omega
  obtain ⟨Y,Z,o⟩ := W.optimal_exists hn (by omega) (penaltySize t)⁻¹
  have hb := (rounds_budget _ ht).1
  obtain ⟨hy,hz⟩ := W.optimal_short o hn
  refine ⟨Y,W.gap Y Z,o.left,hy,W.gap_nonneg hy hz (by omega) (by omega),
    ?_,W.self_le hy hz h1,?_⟩
  · have hf := W.first o hn (by omega) (by positivity)
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm _ (penaltySize t)⁻¹]
    exact hf
  · simpa only [Nat.cast_succ] using W.optimal hP i hL ht hn o cap

end QIso.Entropy.Window
