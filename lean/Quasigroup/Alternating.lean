import Quasigroup.OptimalPair
import Quasigroup.IidSum

/-! Instantiate the conditional projection inequality with actual
independent columns. The rows may use any fixed exchange pattern. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Prob
open Law

variable {G Λ : Type*} [Fintype G] [AddCommGroup G] [Fintype Λ]

def pick (P Q : Prob G) (s : Bool) (w : Occupied P.p × Occupied Q.p) :=
  if s then Q.val w.2 else P.val w.1

omit [AddCommGroup G] in
theorem pick_law (P Q : Prob G) (s : Bool) :
    ofVar (P.draw.prod Q.draw) (pick P Q s) = if s then Q else P := by
  cases s
  · exact (of_eq.mpr (fun f => P.draw.left_avg Q.draw (f ∘ P.val))).trans (realize_of P)
  · exact (of_eq.mpr (fun f => P.draw.right_avg Q.draw (f ∘ Q.val))).trans (realize_of Q)

def row (P Q : Prob G) (n : ℕ) (s : ℕ → Bool) := ∑ i ∈ range n, if s i then Q else P

def center (P Q : Prob G) := (P.entropy + Q.entropy)/2

theorem total_row (P Q : Prob G) (n : ℕ) (s : ℕ → Bool) :
    ((P.draw.prod Q.draw).iid (Fin n)).ent
      (totalAt (entry n (fun i => pick P Q (s i))) n) = (P.row Q n s).entropy := by
  rw [← ent_of,sum_row]
  simp only [pick_law,row]

omit [AddCommGroup G] in
theorem raw_pair (P Q : Prob G) (s : Bool) :
    (P.draw.prod Q.draw).ent (pick P Q s) +
    (P.draw.prod Q.draw).ent (pick P Q (!s)) = 2*P.center Q := by
  rw [← ent_of,← ent_of _ (pick P Q (!s)),pick_law,pick_law]
  cases s <;> simp [center] <;> ring

theorem entry_law (P Q : Prob G) (n i : ℕ) (s : ℕ → Bool) (hi : i < n) :
    ofVar ((P.draw.prod Q.draw).iid (Fin n)) (entry n (fun j => pick P Q (s j)) i) =
      if s i then Q else P := by
  rw [← pick_law P Q (s i)]
  apply of_eq.mpr
  rw [show entry n (fun j => pick P Q (s j)) i = fun w => pick P Q (s i) (w ⟨i,hi⟩) by
      funext w; simp [entry,hi]]
  exact (P.draw.prod Q.draw).same_marginal (I := Fin n) ⟨i,hi⟩ (pick P Q (s i))

theorem row_pair (P Q : Prob G) (n : ℕ) (s : ℕ → Bool) :
    ((P.draw.prod Q.draw).iid (Fin n)).ent (history (entry n (fun i => pick P Q (s i))) n) +
    ((P.draw.prod Q.draw).iid (Fin n)).ent (history (entry n (fun i => pick P Q (!s i))) n)
      = (n:ℝ)*(2*P.center Q) := by
  rw [row_entropy,row_entropy,← sum_add_distrib]
  simp only [raw_pair,sum_const,card_range,nsmul_eq_mul]

theorem paired_sums (P Q : Prob G) (n : ℕ) (s : ℕ → Bool) :
    P.row Q n s + P.row Q n (fun i => !s i) = n • (P+Q) := by
  rw [row,row,← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range n, (P+Q) := by
      exact sum_congr rfl fun i _ => by cases s i <;> simp [add_comm]
    _ = _ := by rw [sum_const,card_range]

theorem Optimal.project {P Q : Prob G} {τ : Law Λ} {N : Λ → G} {β : ℝ}
    (o : Optimal P Q τ N β) (hb : 0 ≤ β) (n : ℕ) (hn : 0 < n) (s : ℕ → Bool) :
    (n • (P+Q)).entropy ≤ P.center Q + P.gap Q +
      (1+β) * ((P.row Q n s).center (P.row Q n (fun i => !s i)) - P.center Q) := by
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
  have hxy (i : ℕ) (hi : i < l+1) : ν.ent (X i) + ν.ent (Y i) = 2*P.center Q := by
    rw [← ent_of,← ent_of _ (Y i),hx i hi,hy i hi]
    cases s i <;> simp [center] <;> ring
  have hq (i : ℕ) (hi : i < l+1) :
      (ν.prod ν).ent (cols X Y i) = P.center Q + P.gap Q := by
    rw [cols,← ent_of,← add_of,hx i hi,hy i hi]
    cases s i <;> simp [center,gap,add_comm]
  have hr := P.row_pair Q (l+1) s
  push_cast at hr
  have h := ν.projection ν τ X Y N s (fun i => !s i) l hb hxy hq hr
    (fun i hi => o.exchange (s i) (hx i (by omega)) (hy i (by omega)) _ _)
  have hw (u : ℕ → Bool) : ofVar ν (totalAt (entry (l+1) (fun i => pick P Q (u i))) (l+1)) =
      P.row Q (l+1) u := by
    rw [sum_row]
    simp only [μ,pick_law,row]
  unfold X Y at h
  rw [← ent_of,← add_of,hw s,hw (fun i => !s i),paired_sums,
      ← ent_of ν (totalAt _ _),← ent_of ν (totalAt (entry _ (fun i => pick P Q (!s i))) _),
      hw s, hw (fun i => !s i)] at h
  exact h

end QIso.Entropy.Prob
