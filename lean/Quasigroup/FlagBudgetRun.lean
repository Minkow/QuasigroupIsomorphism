import Quasigroup.FlagBudgetNormalize
import Quasigroup.StackVisits

/-! An arbitrary search procedure is charged only at its actual forks. It may stop early with no output. All visited states inherit the original mass and number of flags. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagBudget
universe u v w
variable {τ x y z t c : ℝ} {a b d k n : ℕ}
open Piece
variable {L M : Row} {D E : Board}
open Stack
variable {X : Type u} {Y : Type v} {Z : Type w}
  {P : Script X Y} {B : X → Board} {s v : X}

def Local (τ : ℝ) (B : X → Board) (P : Script X Y) :=
  ∀ s k (h : 0 < k) c, P s = .fork k h c →
    ∀ i, ∃ t, Move τ (B s) (B (c i)) t ∧ Real.logb 2 k ≤ t

variable (p : 4 ≤ τ) (l : Local τ B P)
include l

theorem unchanged (vst : Seen P s v) :
    mass (B v) = mass (B s) ∧ (B v).length = (B s).length := by
  induction vst with
  | start => exact ⟨rfl,rfl⟩
  | child _ e i ih =>
    obtain ⟨_,h,_⟩ := l _ _ _ _ e i
    exact ⟨h.same.1.trans ih.1,h.same.2.trans ih.2⟩

theorem sized (p : 4 ≤ τ) : Sized P (value τ ∘ B) := by
  refine ⟨fun s => (value_bound p (B s)).1,?_⟩
  intro x
  cases e : P x with
  | stop => trivial
  | fork k j c =>
    intro i
    obtain ⟨t,g,f⟩ := l _ _ _ _ e i
    dsimp only [Function.comp_apply]
    linarith [g.decreases p]

theorem nodes (p : 4 ≤ τ) (s : X) (n : ℕ) (card : mass (B s) ≤ d) :
    ((run P n s).nodes : ℝ) ≤ 2^(23*τ*d) := by
  refine ((sized l p).nodes n s).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  exact (value_bound p (B s)).2.trans (mul_le_mul_of_nonneg_left card (by linarith))

theorem at_call (p : 4 ≤ τ) (card : mass (B s) ≤ d) (vst : v ∈ visits P n s)
    (ok : Normal τ (B v)) : height (B v)*τ ≤ d+(B s).length*τ := by
  obtain ⟨h,e⟩ := unchanged l (visited vst)
  linarith [show height (B v)*τ ≤ mass (B s)+(B s).length*τ by
    simpa only [h,e] using short p ok]

end QIso.FlagBudget

