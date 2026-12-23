import Quasigroup.PlotAudit

/-! The induction starts with actual inputs, covers the arity-one boundary by the zero graph, and charges each exceptional fraction once. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
namespace Plan
variable (p : Plan s) (M : Finset (Cell s →+ B.V)) (P : Cell (B::s) → Prop)
variable {τ L γ : ℝ}

theorem unary (C : Block.{u}) (Q : Cell [C] → Prop) (N : Finset (Cell [] →+ C.V))
    (a : 0 ≤ L) (z : (0 : Cell [] →+ C.V) ∈ N) (d : Sparse.Dichotomy (fibers Q) L)
    (h : ¬ Alert τ L (step N empty) Q) :
    density (residual Q N) ≤ L*density Q := by
  have u := Sparse.oversized (fibers Q) L a d
  rw [fraction] at u
  refine le_trans ?_ u
  refine mean_le fun x => mono (p := residual Q N x)
    (q := Sparse.large (fibers Q) L x) ?_
  rw [constant x]
  intro t
  exact lt_of_not_ge fun b => h (.single b (no_hit _ _ _ t z))

theorem advance (l : 0 ≤ L) (g : 0 ≤ γ) (h : Ready τ L γ (step M p) P)
    (a : ¬ Alert τ L (step M p) P) :
    Ready τ L γ p (residual P M) ∧ ¬ Alert τ L p (residual P M) ∧
    density (residual P M) ≤ L*density P + γ := by
  have j : ¬ Alert τ L p (residual P M) := fun w => a (.earlier w)
  cases h with
  | unary z d =>
    exact ⟨.nil,j,(unary _ _ _ l z d a).trans (le_add_of_nonneg_right g)⟩
  | more d t r =>
    refine ⟨r,j,?_⟩
    rcases Sparse.next_step _ M τ _ L l d t with ⟨e,v⟩|w
    · exact (a (.current e v)).elim
    rw [fraction] at w
    exact w.le

theorem cumulative {d e : ℝ} (l : 1 ≤ L) (g : 0 ≤ γ) (n : ℕ)
    (h : e ≤ L*d+γ) :
    L^n * (e+n*γ) ≤ L^(n+1) * (d+((n+1:ℕ):ℝ)*γ) := by
  rw [pow_succ,mul_assoc,Nat.cast_succ]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
  have r := mul_le_mul_of_nonneg_left l (mul_nonneg (add_nonneg (Nat.cast_nonneg n)
    (by norm_num : (0:ℝ) ≤ 1)) g)
  linarith only [h,r]

theorem loss (Q : Cell s → Prop) (l : 1 ≤ L) (g : 0 ≤ γ) (h : Ready τ L γ p Q)
    (a : ¬ Alert τ L p Q) :
    density (p.finalSet Q) ≤ L^s.length * (density Q + s.length*γ) := by
  induction p with
  | empty => simp [finalSet]
  | @step s B M p ih =>
    obtain ⟨i,j,v⟩ := advance p M Q (le_trans zero_le_one l) g h a
    exact (ih _ i j).trans (cumulative l g s.length v)

end Plan

end QIso.Plot

