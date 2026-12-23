import Quasigroup.HighRank

/-! Returning from the optimizing law Y to the original input law N.
A single correlated triangle suffices for the transfer. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob Mask
variable {G : Type*} [AddCommGroup G] [Fintype G] {W : Window G}
    {N Y : Prob G} {p r t : ℕ}

theorem transfer (hn : W.Short N 1) (hy : W.Short Y 1)
    {D : AddSubgroup G} (B : W.Packed D r) (cap : max r 1 + 1 ≤ W.radius) :
    W.cost N D ≤ W.cost Y D + 2*W.distance Y N := by
  let μ := (Law.uniform D).prod N.draw
  let X (a : D × Occupied N.p) := a.1.val
  let Z (a : D × Occupied N.p) := -N.val a.2
  have h₁ : ofVar μ X = flat D :=
    of_eq.mpr fun f => (Law.uniform D).left_avg N.draw (f ∘ Subtype.val)
  have h₂ : ofVar μ Z = N.reflect :=
    of_eq.mpr fun f => (Law.uniform D).right_avg N.draw (fun a => f (-N.val a))
  have h₃ : ofVar μ (X-Z) = flat D + N := by
    conv_rhs => rw [flat,← realize_of N,add_of]
    have h : X-Z = Law.plus (fun a : D => a.val) N.val := by
      funext a
      simp [X,Z,Law.plus]
    rw [h]
  have h := W.through μ (X := X) (Y := Z) (r := r) (s := 1)
    (fun a => B.short a.1) (fun a => (W.neg _).le.trans (hn a.2)) hy cap
  rw [h₁,h₂,h₃,add_comm (flat D) N,add_comm (flat D) Y,add_comm N.reflect Y] at h
  have h₄ := W.noise hy (W.short_reflect hn) (by omega) (by omega)
  unfold Window.cost Window.distance
  linarith

theorem log_face (W : Window G) (h : fromFace N Y) :
    logValues (W.see Y.val) ≤ logValues (W.see N.val) := by
  haveI := Y.draw.nonempty
  have e : Set.range (W.see Y.val) ⊆ Set.range (W.see N.val) := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := occupied_mem h a
    exact ⟨b,congrArg W.view hb⟩
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Set.ncard_le_ncard e))

theorem penalty_bounds {k b K d : ℝ} (hb : 1 ≤ b) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (h : k+d/b ≤ (1+2/b)*(2*K)) (hK : 0 ≤ K) :
    k ≤ 6*K ∧ d ≤ 2*(b+2)*K := by
  have hb' : 0 < b := by linarith
  have h₂ : 2/b ≤ 2 := (div_le_iff₀ hb').mpr (by linarith)
  have h₃ : d/b ≤ (1+2/b)*(2*K) := by linarith
  have e : (1+2/b)*(2*K)*b = 2*(b+2)*K := by field_simp
  rw [← e]
  exact ⟨by linarith [div_nonneg hd hb'.le,mul_le_mul_of_nonneg_right h₂ hK],
    (div_le_iff₀ hb').mp h₃⟩

variable [Fact p.Prime]

/-- The strict positive slack in B also covers K = 0. -/
theorem one_sample (hP : ∀ x : G, p • x = 0) (hn : W.Short N 1)
    (L : ℕ) (hLp : 0 < L) (hL : p ≤ 2^L) (ht : 0 < t)
    (cap : 12*(t+1)*L ≤ W.radius) {K B : ℝ}
    (hK : 0 ≤ K) (supp : logValues (W.see N.val) ≤ W.H N + K)
    (dbl : W.distance N N ≤ 2*K) (hb : 1 ≤ penaltySize t)
    (spread : 8*(1+K+4*(penaltySize t+2)*K) ≤ W.H N + K - (t:ℝ)*Real.logb 2 p)
    (budget : 12*(penaltySize t+2+7*L)*K ≤ B) (hB : 0 < B) :
    ∃ D : AddSubgroup G, W.Packed D (t*2) ∧
      (t:ℝ)*Real.logb 2 p/2 ≤ W.width D ∧ W.width D ≤ (t:ℝ)*Real.logb 2 p ∧
      W.cost N D ≤ 2*B := by
  obtain ⟨Y,k,face,hy,hk,pen,_,cost⟩ := W.masking N hn hP L hLp hL ht cap
  have cr : 12*(t+1) ≤ W.radius :=
    (Nat.le_mul_of_pos_right _ hLp).trans cap
  have hpos : 0 < penaltySize t := by linarith
  obtain ⟨hk',hd⟩ := penalty_bounds hb hk (W.dist_nonneg hy hn (by omega) (by omega))
    (pen.trans (mul_le_mul_of_nonneg_left dbl (by positivity))) hK
  have hs := (W.log_face face).trans supp
  have hi : 8*(1+(W.H N+K)-Y.draw.ent (W.see Y.val)) ≤
      W.H N + K - (t:ℝ)*Real.logb 2 p := by
    rw [← W.H_draw]
    have h := (abs_le.mp (W.abs_diff hy hn (by omega) (by omega))).1
    linarith
  have hc : (samples Y.draw t).avg (fun w => W.cost N (span Y.val w)) ≤ B := by
    have step (w : Samples (Occupied Y.p) t) :=
      W.transfer hn hy (packed_span hP hy w (by omega)) (by omega)
    have h := (samples Y.draw t).avg_mono step
    rw [avg_add,avg_const] at h
    have he := mul_le_mul_of_nonneg_left hk'
      (show 0 ≤ penaltySize t+1+14*(L:ℝ) by positivity)
    linarith only [h,cost,he,hd,hK,budget,mul_nonneg hpos.le hK]
  have hcost (w : Samples (Occupied Y.p) t) : 0 ≤ W.cost N (span Y.val w) := by
    have hd := packed_span hP hy w (by omega)
    have hf : W.Short (flat (span Y.val w)) (t*2) := (W.fits_of _ _ _).mpr hd.short
    exact sub_nonneg.mpr (W.noise hn hf (by omega) hd.cap)
  have hw := expected_width Y.draw hP hy hs hi (by omega : t*2 ≤ W.radius)
  obtain ⟨w,large,cheap⟩ := high_and_cheap (samples Y.draw t) _ _
    (mul_pos (Nat.cast_pos.mpr ht) (logprime p)) hB (W.span_width hP Y.val)
    hcost hw hc
  exact ⟨_,packed_span hP hy w (by omega),large,W.span_width hP Y.val w,cheap⟩

end QIso.Entropy.Window
