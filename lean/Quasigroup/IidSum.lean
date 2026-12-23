import Quasigroup.Convolution

/-! Entropy of dependent vectors, and the distribution of the sum of
independent observations, with all zero- and one-column cases included. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law

namespace Law
variable {Ω Δ I A G : Type*} [Fintype Ω] [Fintype Δ] [Fintype I] [DecidableEq I]
    (μ : Law Ω) (ν : Law Δ)

theorem average_equiv (e : Ω ≃ Δ) (he : ∀ i, μ.p i = ν.p (e i)) (f : Δ → ℝ) :
    μ.avg (fun w => f (e w)) = ν.avg f :=
  Fintype.sum_equiv e _ _ fun i => by dsimp; rw [he]

theorem split_iid {n : ℕ} (f : (Fin (n+1) → Ω) → ℝ) :
    (μ.iid (Fin (n+1))).avg f =
      (μ.prod (μ.iid (Fin n))).avg (fun w => f (Fin.cons w.1 w.2)) := by
  let e := Fin.consEquiv (n := n) fun _ => Ω
  have he (w : Ω × (Fin n → Ω)) :
      (μ.prod (μ.iid (Fin n))).p w = (μ.iid (Fin (n+1))).p (e w) := by
    simp only [prod, iid, e, Fin.consEquiv_apply]
    rw [Fin.prod_univ_succ]
    simp
  exact ((μ.prod (μ.iid (Fin n))).average_equiv _ e he f).symm

variable [AddCommGroup G]

theorem vector_le (X : I → Ω → G) :
    μ.ent (fun w i => X i w) ≤ ∑ i, μ.ent (X i) := by
  let restrict (s : Finset I) (w : Ω) (i : I) := if i ∈ s then X i w else 0
  have bound (s : Finset I) : μ.ent (restrict s) ≤ ∑ i ∈ s, μ.ent (X i) := by
    induction s using Finset.induction_on with
    | empty =>
      have h : restrict ∅ = fun _ _ => 0 := by funext w j; simp [restrict]
      rw [h,constant,sum_empty]
    | @insert i s hi ih =>
      have h : Determines (fun w => (X i w,restrict s w)) (restrict (insert i s)) := by
        intro a b e
        obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
        funext j
        by_cases hji : j = i
        · simp [hji,restrict,e₁]
        · simpa [restrict,hji] using congrFun e₂ j
      rw [sum_insert hi]
      exact (μ.mono h).trans ((μ.subadd _ _).trans (add_le_add le_rfl ih))
  simpa [restrict] using bound univ

end Law
namespace Prob
variable {G Ω : Type*} [Fintype G] [Fintype Ω] [AddCommGroup G] (μ : Law Ω)

theorem sum_iid (n : ℕ) (X : Fin n → Ω → G) :
    ofVar (μ.iid (Fin n)) (fun w => ∑ i : Fin n, X i (w i)) =
    ∑ i : Fin n, ofVar μ (X i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty]
    exact zero_of _
  | succ n ih =>
    rw [Fin.sum_univ_succ,← ih (fun i => X i.succ),add_of]
    apply of_eq.mpr
    intro f
    rw [split_iid]
    refine avg_congr _ fun x => ?_
    dsimp only
    rw [Fin.sum_univ_succ]
    simp [plus]

theorem sum_identical (n : ℕ) (X : Ω → G) :
    ofVar (μ.iid (Fin n)) (fun w => ∑ i : Fin n, X (w i)) = n • ofVar μ X := by
  simpa using sum_iid μ n (fun _ => X)

theorem sum_row (n : ℕ) (X : ℕ → Ω → G) :
    ofVar (μ.iid (Fin n)) (totalAt (entry n X) n) = ∑ i ∈ range n, ofVar μ (X i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => ofVar μ (X i)),
    ← sum_iid μ n (fun i : Fin n => X i)]
  congr 1
  funext w
  rw [totalAt,← Fin.sum_univ_eq_sum_range]
  simp [entry]

end Prob
end QIso.Entropy
