import Quasigroup.PlotLoss

/-! A complete cover or a concrete small point list. The inequality is applied only at arity zero, where a nonempty residual has density exactly one. -/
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

theorem endpoint (Q : Cell ([] : Shape.{u}) → Prop) (h : Q 0) : density Q = 1 := by
  have e (x) : Q x := (constant x).symm ▸ h
  exact (mean_congr (g := fun _ => (1:ℝ)) fun x => if_pos (e x)).trans (mean_const _)

theorem cover (Q : Cell s → Prop) (l : 1 ≤ L) (g : 0 ≤ γ) (h : Ready τ L γ p Q)
    (w : L^s.length * (density Q+s.length*γ) < 1) :
    Alert τ L p Q ∨ p.Covers Q := by
  by_cases a : Alert τ L p Q
  · exact Or.inl a
  refine Or.inr ((iff_final p Q).mpr fun e => ?_)
  exact w.not_ge ((endpoint _ e).symm.trans_le (loss p Q l g h a))

def Bounded (W : ℕ) : {s : Shape.{u}} → Plan s → Prop
  | _, empty => True
  | _, step M p => M.card ≤ W ∧ p.Bounded W

theorem count {W : ℕ} (v : Bounded W p) : p.names.length ≤ s.length*W := by
  rw [length]
  induction p with
  | empty => simp [amount]
  | step M p ih =>
    rw [amount,List.length_cons,Nat.succ_mul,add_comm M.card]
    exact Nat.add_le_add (ih v.2) v.1

theorem exhaustive (Q : Cell s → Prop) {W : ℕ} (v : Bounded W p)
    (l : 1 ≤ L) (g : 0 ≤ γ) (h : Ready τ L γ p Q)
    (w : L^s.length * (density Q+s.length*γ) < 1) :
    Alert τ L p Q ∨ (p.names.length ≤ s.length*W ∧ p.Covers Q ∧
      ∀ z ∈ p.names, z.domain.length+1 = s.length) := by
  rcases cover p Q l g h w with a|a
  · exact Or.inl a
  exact Or.inr ⟨count p v,a,fun z _ => z.lower⟩

end Plan

end QIso.Plot

