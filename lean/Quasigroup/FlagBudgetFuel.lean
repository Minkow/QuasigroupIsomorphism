import Quasigroup.FlagBudgetRun

/-! Depth three times the original bit mass, plus one final read, suffices. The cost potential bounds all nodes independently of this truncation. -/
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

variable {R : Y → Z → Prop} {F : X → Z → Prop} (l : Local τ B P)
include l

theorem enough (g : Exact P R F) (h : depth (B s) < n) (z : Z) :
    F s z ↔ hit R (run P n s) z := by
  induction n generalizing s with
  | zero => exact (not_lt.mpr (depth_bounds (B s)).1 (by simpa using h)).elim
  | succ n ih =>
    rw [g s z,run]
    cases e : P s with
    | stop => rfl
    | fork k p c =>
      rw [Instruction.expand,Instruction.means,hit_branch]
      apply exists_congr
      intro i
      obtain ⟨_,v,_⟩ := l s k p c e i
      rw [Nat.cast_succ] at h
      exact ih (by linarith [v.faster])

theorem run_all (p : 4 ≤ τ) (g : Exact P R F) (s : X) (card : mass (B s) ≤ d) :
    ((run P (3*d+1) s).nodes : ℝ) ≤ 2^(23*τ*d) ∧
    ∀ z, F s z ↔ ∃ y ∈ collect (run P (3*d+1) s), R y z := by
  refine ⟨nodes l p _ _ card,fun z => (enough l g ?_ z).trans (hit_iff _ _ _)⟩
  push_cast
  linarith [(depth_bounds (B s)).2]

end QIso.FlagBudget

