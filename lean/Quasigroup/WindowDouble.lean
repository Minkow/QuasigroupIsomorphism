import Quasigroup.WindowRows

/-! Doubling in formal coordinates with observed entropy.
For a noise block of 2m letters, the last projection needs length 4m. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {Ω G : Type*} [AddCommGroup G] [Fintype G] (W : Window G)
  {P Q N : Prob G} {β b : ℝ}

theorem optimal_short (o : W.Optimal P Q N β) (hn : W.Short N 1) :
    W.Short P 1 ∧ W.Short Q 1 := by
  refine ⟨W.face_short o.left hn,?_⟩
  simpa only [reflect_twice] using W.short_reflect (W.face_short o.right hn)

omit [Fintype G] in
theorem seen_row [Fintype Ω] (μ : Law Ω) (X : ℕ → Ω → G) (n : ℕ) :
    (μ.iid (Fin n)).ent (history (W.seen (entry n X)) n) =
      ∑ i ∈ range n, μ.ent (W.see (X i)) := by
  refine Eq.trans ?_ (μ.row_entropy n (W.seen X))
  apply Law.change
  intro a b
  rw [history_eq,history_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp [entry,seen,see,hi]

theorem paired (P Q : Prob G) (n : ℕ) (s : ℕ → Bool) :
    let μ := (P.draw.prod Q.draw).iid (Fin n)
    μ.ent (history (W.seen (entry n (fun i => pick P Q (s i)))) n) +
    μ.ent (history (W.seen (entry n (fun i => pick P Q (!s i)))) n)
      = (n:ℝ)*(2*W.mid P Q) := by
  intro μ
  have e (i : ℕ) :
      (P.draw.prod Q.draw).ent (W.see (pick P Q (s i))) +
      (P.draw.prod Q.draw).ent (W.see (pick P Q (!s i))) = 2 * W.mid P Q := by
    rw [← W.H_of,← W.H_of _ (pick _ _ (!s i)),pick_law,pick_law]
    cases s i <;> simp [mid] <;> ring
  unfold μ
  rw [seen_row,seen_row,← sum_add_distrib]
  simp only [e,sum_const,card_range,nsmul_eq_mul]

theorem project (o : W.Optimal P Q N β) (hb : 0 ≤ β) (hN : W.Short N 1)
    (n : ℕ) (hn : 0 < n) (cap : n*2 ≤ W.radius) (s : ℕ → Bool) :
    W.H (n • (P+Q)) ≤ W.mid P Q + W.gap P Q +
      (1+β) * (W.mid (P.row Q n s) (P.row Q n (fun i => !s i)) - W.mid P Q) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let μ := P.draw.prod Q.draw
  let ν := μ.iid (Fin (l+1))
  let X := entry (l+1) (fun i => pick P Q (s i))
  let Y := entry (l+1) (fun i => pick P Q (!s i))
  have hx (i : ℕ) (hi : i < l+1) : ofVar ν (X i) = if s i then Q else P :=
    entry_law P Q (l+1) i s hi
  have hy (i : ℕ) (hi : i < l+1) : ofVar ν (Y i) = if s i then P else Q := by
    refine (entry_law P Q (l+1) i (fun j => !s j) hi).trans ?_
    cases s i <;> rfl
  obtain ⟨hp,hq'⟩ := W.optimal_short o hN
  have rx : W.RowFits X (l+1) 1 := by
    intro i hi
    rw [← W.fits_of ν,hx i hi]
    split <;> assumption
  have ry : W.RowFits Y (l+1) 1 := by
    intro i hi
    rw [← W.fits_of ν,hy i hi]
    split <;> assumption
  have hxy (i : ℕ) (hi : i < l+1) :
      ν.ent (W.seen X i) + ν.ent (W.seen Y i) = 2*W.mid P Q := by
    rw [seen,seen,← W.H_of,← W.H_of _ (Y i),hx i hi,hy i hi]
    cases s i <;> simp [mid] <;> ring
  have hq (i : ℕ) (hi : i < l+1) :
      (ν.prod ν).ent (W.seen (cols X Y) i) = W.mid P Q + W.gap P Q := by
    rw [seen,cols,← W.H_of,← add_of,hx i hi,hy i hi]
    cases s i <;> simp [mid,Window.gap,add_comm]
  have hr := W.paired P Q (l+1) s
  push_cast at hr
  have h := W.projection ν ν X Y N s l hb rx ry cap hxy hq hr
    (fun i hi => W.exchange o (s i) (hx i (by omega)) (hy i (by omega)) _ _)
  have hw (u : ℕ → Bool) : ofVar ν (totalAt (entry (l+1) (fun i => pick P Q (u i))) (l+1)) =
      P.row Q (l+1) u := by
    rw [sum_row]
    simp only [μ,pick_law,Prob.row]
  unfold X Y at h
  rw [← W.H_of,← add_of,hw s,hw (fun i => !s i),paired_sums,
      ← W.H_of ν (totalAt _ _),← W.H_of ν (totalAt (entry _ (fun i => pick P Q (!s i))) _),
      hw s,hw (fun i => !s i)] at h
  exact h

theorem double (o : W.Optimal P Q N b⁻¹) (hb : 0 < b) (hn : W.Short N 1)
    (m : ℕ) (hm : 0 < m) (cap : 4*m ≤ W.radius) :
    W.H ((m+m) • (P+Q)) - W.H (m • (P+Q)) ≤
      W.gap P Q + (W.H (m • (P+Q)) - W.mid P Q)/b := by
  have h := W.project o (by positivity) hn (m+m) (by omega) (by omega)
    (fun i => decide (m ≤ i))
  rw [balanced,balanced_other] at h
  unfold mid at *
  rw [div_eq_mul_inv _ b]
  linarith

theorem near (o : W.Optimal P Q N b⁻¹) (hb : 0 < b) (hn : W.Short N 1)
    (i : ℕ) (hi : 2*(i:ℝ)+1 ≤ b) (cap : 4*2^i ≤ W.radius) :
    W.H ((2^i : ℕ) • (P+Q)) - W.mid P Q ≤ (2*(i:ℝ)+1)*W.gap P Q := by
  induction i with
  | zero => simp [Window.gap,mid]
  | succ i ih =>
    rw [pow_succ] at cap
    have hm : 0 < 2^i := by positivity
    push_cast at hi ⊢
    have hi' : 2*(i:ℝ)+1 ≤ b := by linarith
    have h := ih hi' (by omega)
    obtain ⟨hp,hq⟩ := W.optimal_short o hn
    have h₁ := h.trans (mul_le_mul_of_nonneg_right hi'
      (W.gap_nonneg hp hq (by omega) (by omega)))
    have h₂ : (W.H ((2^i : ℕ) • (P+Q)) - W.mid P Q)/b ≤ W.gap P Q := by
      rw [div_le_iff₀ hb,mul_comm]
      exact h₁
    have h₃ := W.double o hb hn (2^i) (by positivity) (by omega)
    rw [pow_succ,mul_two]
    linarith

theorem noise_estimates (o : W.Optimal P Q N b⁻¹) (hb : 0 < b) (hn : W.Short N 1)
    (i : ℕ) (hi : 2*(i:ℝ)+1 ≤ b) (cap : 4*2^i ≤ W.radius) :
    W.H ((2^i : ℕ) • (P+Q)) ≤ W.mid P Q + b*W.gap P Q ∧
    W.increment ((2^i : ℕ) • (P+Q)) ≤ 2*W.gap P Q := by
  obtain ⟨hp,hq⟩ := W.optimal_short o hn
  have hm : 0 < 2^i := by positivity
  have h := (W.near o hb hn i hi cap).trans (mul_le_mul_of_nonneg_right hi
    (W.gap_nonneg hp hq (by omega) (by omega)))
  refine ⟨by linarith,?_⟩
  have h₂ : (W.H ((2^i : ℕ) • (P+Q)) - W.mid P Q)/b ≤ W.gap P Q := by
    rw [div_le_iff₀ hb,mul_comm]
    exact h
  have h₃ := W.double o hb hn (2^i) (by positivity) cap
  rw [Window.increment,← add_smul]
  linarith

end QIso.Entropy.Window
