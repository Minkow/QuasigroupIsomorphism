import Quasigroup.SmallSet

/-! A common witness of high observed rank and low noise cost.
The coupling uses one weighted average instead of two tail estimates. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob Mask
variable {Ω G : Type*} [AddCommGroup G] [Fintype Ω] [Finite G] {W : Window G}
    {p t : ℕ} [Fact p.Prime] (μ : Law Ω) {M : ℝ}

theorem logprime (p : ℕ) [hp : Fact p.Prime] : 0 < Real.logb 2 p :=
  Real.logb_pos (by norm_num) (by exact_mod_cast hp.out.one_lt)

theorem expected_step (hP : ∀ x : G, p • x = 0) {X : Ω → G} (hx : W.Fits X 1)
    (hM : logValues (W.see X) ≤ M) (w : Samples Ω t)
    (spread : 8*(1+M-μ.ent (W.see X)) ≤ M-(t:ℝ)*Real.logb 2 p)
    (cap : (t+1)*2 ≤ W.radius) (b : Ω) :
    W.width (span X w) + (7/8)*Real.logb 2 p ≤
      μ.avg (fun a => W.width (span X (Fin.cons (a,b) w))) := by
  let hit (a : Ω) : ℝ := if W.view (X a-X b) ∈ W.values (span X w) then 1 else 0
  have h (a : Ω) :
      W.width (span X w) + Real.logb 2 p - Real.logb 2 p * hit a ≤
        W.width (span X (Fin.cons (a,b) w)) := by
    unfold hit
    split
    · rw [mul_one,add_sub_cancel_right]
      exact W.width_mono (tail_span X _ w)
    · rename_i fresh
      rw [mul_zero,sub_zero]
      exact (packed_span hP hx w (by omega)).jump (packed_span hP hx _ cap) hP
        (tail_span X _ w) (head_span X _ w) fresh
  have h' := μ.avg_mono h
  rw [avg_sub,avg_const,avg_mul] at h'
  have hu : μ.avg hit ≤ 1/8 := W.fresh μ hP hx hM w spread cap b
  linarith [mul_le_mul_of_nonneg_left hu (logprime p).le]

theorem expected_width (hP : ∀ x : G, p • x = 0) {X : Ω → G} (hx : W.Fits X 1)
    (hM : logValues (W.see X) ≤ M)
    (spread : 8*(1+M-μ.ent (W.see X)) ≤ M-(t:ℝ)*Real.logb 2 p)
    (cap : t*2 ≤ W.radius) :
    7/8*((t:ℝ)*Real.logb 2 p) ≤ (samples μ t).avg (fun w => W.width (span X w)) := by
  induction t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero]
    rw [← (samples μ 0).avg_const 0]
    exact Law.avg_mono _ fun _ => width_nonneg _ _
  | succ t ih =>
    have l := logprime p
    push_cast at spread ⊢
    have spread' : 8*(1+M-μ.ent (W.see X)) ≤ M-(t:ℝ)*Real.logb 2 p := by
      linarith
    have h := ih spread' (by omega)
    have step (w : Samples Ω t) : W.width (span X w) + 7/8*Real.logb 2 p ≤
        (μ.prod μ).avg (fun x => W.width (span X (Fin.cons x w))) := by
      rw [avg_prod,avg_swap,← μ.avg_const (W.width (span X w)+7/8*Real.logb 2 p)]
      exact μ.avg_mono (expected_step μ hP hx hM w spread' cap)
    have k := (samples μ t).avg_mono step
    rw [avg_add,avg_const] at k
    rw [samples,split_iid,avg_prod,avg_swap]
    apply le_trans _ k
    linarith

omit [Finite G] in
theorem high_and_cheap {T B : ℝ} (width cost : Ω → ℝ) (ht : 0 < T) (hb : 0 < B)
    (cap : ∀ w, width w ≤ T) (nonneg : ∀ w, 0 ≤ cost w)
    (hw : 7/8*T ≤ μ.avg width) (hc : μ.avg cost ≤ B) :
    ∃ w, T/2 ≤ width w ∧ cost w ≤ 2*B := by
  obtain ⟨w,hw'⟩ := μ.avg_witness (fun w => (4*B)*(T-width w)+T*cost w)
  rw [avg_add,avg_mul,avg_mul,avg_sub,avg_const] at hw'
  have h : (4*B)*(T-width w)+T*cost w ≤ 3/2*T*B := by
    linarith [mul_le_mul_of_nonneg_left hw hb.le,mul_le_mul_of_nonneg_left hc ht.le]
  have hpos := mul_pos ht hb
  refine ⟨w,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hb
    linarith [mul_nonneg ht.le (nonneg w)]
  · apply le_of_mul_le_mul_left _ ht
    linarith [mul_nonneg hb.le (sub_nonneg.mpr (cap w))]

omit [Finite G] in
theorem choose_sample [Fintype G] (hP : ∀ x : G, p • x = 0)
    {X : Ω → G} (hx : W.Fits X 1) (hM : logValues (W.see X) ≤ M)
    (spread : 8*(1+M-μ.ent (W.see X)) ≤ M-(t:ℝ)*Real.logb 2 p)
    (ht : 0 < t) (cap : t*2 ≤ W.radius)
    {B : ℝ} (hb : 0 < B)
    (hc : (samples μ t).avg (fun w => W.cost (ofVar μ X) (span X w)) ≤ B) :
    ∃ w : Samples Ω t, (t:ℝ)*Real.logb 2 p / 2 ≤ W.width (span X w) ∧
      W.cost (ofVar μ X) (span X w) ≤ 2*B := by
  have h (w : Samples Ω t) : 0 ≤ W.cost (ofVar μ X) (span X w) := by
    have hs := packed_span hP hx w cap
    have hf : W.Short (flat (span X w)) (t*2) := (W.fits_of _ _ _).mpr hs.short
    exact sub_nonneg.mpr (W.noise ((W.fits_of μ X _).mpr hx) hf (by omega) cap)
  exact high_and_cheap (samples μ t) _ _ (mul_pos (Nat.cast_pos.mpr ht) (logprime p)) hb
    (W.span_width hP X) h (expected_width μ hP hx hM spread cap) hc

end QIso.Entropy.Window
