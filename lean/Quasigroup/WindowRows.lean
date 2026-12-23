import Quasigroup.WindowColumn

/-! Last-column recovery in the bounded setting. Knowing the total
means knowing its observed value, never its coefficient vector. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {Ω Δ G : Type*} [AddCommGroup G] (W : Window G)

def seen (X : ℕ → Ω → G) (i : ℕ) := W.see (X i)

def historyAt (X : ℕ → Ω → G) (n k : ℕ) (w : Ω) :=
  (W.see (totalAt X n) w,history (W.seen X) k w)

def RowFits (X : ℕ → Ω → G) (n r : ℕ) := ∀ i < n, W.Fits (X i) r

theorem total_fits {X : ℕ → Ω → G} {n r : ℕ} (h : W.RowFits X n r) :
    W.Fits (totalAt X n) (n*r) := by
  intro w
  have e := W.uniform_sum (range n) (fun i => X i w) (r := r)
    fun i hi => h i (mem_range.mp hi) w
  simpa only [card_range] using e

theorem prefix_value {X : ℕ → Ω → G} {n r : ℕ} (h : W.RowFits X n r)
    (cap : n*r ≤ W.radius) (a b : Ω)
    (eq : history (W.seen X) n a = history (W.seen X) n b) :
    W.see (totalAt X n) a = W.see (totalAt X n) b := by
  apply W.sum_eq (range n) (fun i => X i a) (fun i => X i b) (r := r)
    (by simpa using cap)
  · exact fun i hi => h i (mem_range.mp hi) _
  · exact fun i hi => h i (mem_range.mp hi) _
  · exact fun i hi => (history_eq _ _ _ _).mp eq i (mem_range.mp hi)

theorem recover {X : ℕ → Ω → G} {n r : ℕ}
    (h : W.RowFits X (n+1) r) (cap : (n+1)*r ≤ W.radius) (a b : Ω) :
    W.historyAt X (n+1) n a = W.historyAt X (n+1) n b ↔
    history (W.seen X) (n+1) a = history (W.seen X) (n+1) b := by
  refine ⟨?_,fun e => Prod.ext (W.prefix_value h cap a b e) ((history_succ _ _ _ _).mp e).2⟩
  intro e
  have hs := congrArg Prod.snd e
  have ht := congrArg Prod.fst e
  have h' : W.RowFits X n r := fun i hi => h i (by omega)
  rw [Nat.succ_mul] at cap
  have ep := W.prefix_value h' (by omega) a b hs
  have sm (w : Ω) := (W.total_fits h' w).trans (show n*r ≤ W.radius by omega)
  have en (w : Ω) := (h n (by omega) w).trans (show r ≤ W.radius by omega)
  refine (history_succ _ _ _ _).mpr ⟨(W.remove (en a) (en b) (sm a) (sm b) ep).mp ?_,hs⟩
  simp only [historyAt,see,Function.comp_apply,totalAt,sum_range_succ] at ht ⊢
  rw [add_comm (X n a),add_comm (X n b)]
  exact ht

theorem determines {X : ℕ → Ω → G} {Y : ℕ → Δ → G} {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) (hx : W.RowFits X n 1) (hy : W.RowFits Y n 1)
    (cap : n ≤ W.radius) :
    Determines (fun w : Ω × Δ => (W.historyAt X n k w.1,W.historyAt Y n k w.2))
      (W.historyAt (cols X Y) n k) := by
  intro a b he
  simp only [historyAt,Prod.mk.injEq,history_eq] at he ⊢
  have tx (w : Ω) := (W.total_fits hx w).trans (by simpa using cap : n*1 ≤ W.radius)
  have ty (w : Δ) := (W.total_fits hy w).trans (by simpa using cap : n*1 ≤ W.radius)
  rw [column_total]
  refine ⟨W.merge (tx _) (tx _) (ty _) (ty _) he.1.1 he.2.1,?_⟩
  intro i hi
  have hxi (a : Ω) := (hx i (by omega) a).trans (show 1 ≤ W.radius by omega)
  have hyi (a : Δ) := (hy i (by omega) a).trans (show 1 ≤ W.radius by omega)
  exact W.merge (hxi a.1) (hxi b.1) (hyi a.2) (hyi b.2) (he.1.2 _ hi) (he.2.2 _ hi)

variable [Fintype Ω] [Fintype Δ] (μ : Law Ω) (ν : Law Δ)

theorem chain (X : ℕ → Ω → G) (n t : ℕ) :
    (∑ i ∈ range t, μ.cond (W.seen X i) (W.historyAt X n i)) =
      μ.ent (W.historyAt X n t) - μ.ent (W.see (totalAt X n)) := by
  induction t with
  | zero =>
    have he : μ.ent (W.historyAt X n 0) = μ.ent (W.see (totalAt X n)) := by
      refine μ.change fun x y => ?_
      simp [historyAt,history_eq]
    rw [he,sub_self,range_zero,sum_empty]
  | succ t ih =>
    have he : μ.joint (W.seen X t) (W.historyAt X n t) = μ.ent (W.historyAt X n (t+1)) := by
      refine μ.change fun x y => ?_
      simp only [historyAt,Prod.mk.injEq,history_succ]
      tauto
    rw [sum_range_succ,ih,Law.cond,he]
    ring

theorem last_column {X : ℕ → Ω → G} {n r : ℕ}
    (h : W.RowFits X (n+1) r) (cap : (n+1)*r ≤ W.radius) :
    (∑ i ∈ range n, μ.cond (W.seen X i) (W.historyAt X (n+1) i)) =
      μ.ent (history (W.seen X) (n+1)) - μ.ent (W.see (totalAt X (n+1))) := by
  rw [W.chain,μ.change (W.recover h cap)]

omit [Fintype Ω] [Fintype Δ] in
theorem pair_fits {X : ℕ → Ω → G} {Y : ℕ → Δ → G} {n : ℕ}
    (h : W.RowFits X n 1) (k : W.RowFits Y n 1) :
    W.RowFits (cols X Y) n 2 :=
  fun i hi a => (W.add _ _).trans (Nat.add_le_add (h i hi a.1) (k i hi a.2))

variable [Fintype G]

theorem projection (X : ℕ → Ω → G) (Y : ℕ → Δ → G) (N : Prob G)
    (s : ℕ → Bool) (l : ℕ) {h k β : ℝ} (hb : 0 ≤ β)
    (hx : W.RowFits X (l+1) 1) (hy : W.RowFits Y (l+1) 1) (cap : (l+1)*2 ≤ W.radius)
    (hxy : ∀ i < l+1, μ.ent (W.seen X i) + ν.ent (W.seen Y i) = 2*h)
    (hq : ∀ i < l+1, (μ.prod ν).ent (W.seen (cols X Y) i) = h+k)
    (hrows : μ.ent (history (W.seen X) (l+1)) + ν.ent (history (W.seen Y) (l+1)) =
      ((l:ℝ)+1)*(2*h))
    (hmin : ∀ i < l, ∀ a b, W.bill (ofVar μ (X i)) (ofVar ν (Y i)) N (s i) β ≤
      W.bill (givenVar μ (X i) (W.historyAt X (l+1) i) a)
        (givenVar ν (Y i) (W.historyAt Y (l+1) i) b) N (s i) β) :
    (μ.prod ν).ent (W.see (plus (totalAt X (l+1)) (totalAt Y (l+1)))) ≤
      h + k + (1+β) * ((μ.ent (W.see (totalAt X (l+1))) +
      ν.ent (W.see (totalAt Y (l+1))))/2-h) := by
  let Q := cols X Y
  let U i := μ.cond (W.seen X i) (W.historyAt X (l+1) i)
  let V i := ν.cond (W.seen Y i) (W.historyAt Y (l+1) i)
  have hcol (i : ℕ) (hi : i ∈ range l) :
      (h+k) - ((1+β)/2) * (2*h-(U i+V i)) ≤
        (μ.prod ν).cond (W.seen Q i) (W.historyAt Q (l+1) i) := by
    have hi' := mem_range.mp hi
    have hm := W.column μ ν (X i) (Y i) N (s i) _ _ hb
      (fun a => (hx i (by omega) a).trans (by omega))
      (fun b => (hy i (by omega) b).trans (by omega)) (hmin i hi')
    have h₁ := hxy i (by omega)
    have h₂ := hq i (by omega)
    unfold seen cols at h₂
    unfold seen at h₁
    rw [h₁,h₂] at hm
    refine le_trans ?_ (hm.trans ((μ.prod ν).cond_decreases (W.see (Q i))
      (W.determines (by omega) (show i ≤ l+1 by omega) hx hy (by omega))))
    unfold U V seen
    exact le_of_eq (by ring)
  have hs := sum_le_sum hcol
  unfold U V Q at hs
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
    W.last_column μ hx (by omega),W.last_column ν hy (by omega),
    W.last_column (μ.prod ν) (W.pair_fits hx hy) cap] at hs
  have hu := (μ.prod ν).history_le (W.seen Q) (l+1)
  have hs' := sum_congr (s₁ := range (l+1)) rfl (fun i hi => hq i (mem_range.mp hi))
  unfold Q at hu
  rw [hs'] at hu
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,column_total] at hu hs
  have he := congrArg (fun a : ℝ => (1+β)/2 * a) hrows
  dsimp at he
  linarith

end QIso.Entropy.Window
