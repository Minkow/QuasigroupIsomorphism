import Quasigroup.FlagFrameDualTest

/-! Turn primal and dual restrictions into actual legal flag edits. Dualization exchanges sizes, so use the weaker common lower bound for both new pieces. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable (B : Axis.{u}) {m n d : ℕ} {τ : ℝ}
open Wiring.Copies Finset Concentration

theorem strict_lower {L : AddSubgroup B.V} (h : 0 < logOrder L) : ⊥ < L := by
  apply bot_lt_iff_ne_bot.mpr
  rintro rfl
  simp [logOrder] at h

theorem strict_upper {L : AddSubgroup B.V} (h : 0 < Real.logb 2 L.index) : L < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  rintro rfl
  simp [AddSubgroup.index_top] at h

namespace Slice
variable {B}
open FlagBudget (splitCost pointCost)
variable (D : Slice B) {t : ℝ} {P Q : AddAut D.axis.V → Prop}

theorem change_test (k : D.Test τ t P) (e : ∀ a, Q a ↔ P a) : D.Test τ t Q :=
  (show P = Q from funext (fun a => propext (e a).symm)) ▸ k

theorem points (s : Bool) (Y : AddSubgroup (oriented D.axis s).V)
    (h : 0 < logOrder Y) : D.Test τ (pointCost τ (logOrder Y))
      (fun g => pointwise _ Y (orientedAction D.axis s g)) := by
  cases s with
  | false => exact lower_test (strict_lower D.axis h)
  | true =>
    have t : 0 < Real.logb 2 (polar D.axis Y).index := by rw [polar_index]; exact h
    have a := upper_test (τ := τ) (D := D) (strict_upper D.axis t)
    rw [polar_index] at a
    exact change_test _ a (polar_fixed _ _)

theorem cut (s : Bool) (Y : AddSubgroup (oriented D.axis s).V) (p : 0 < τ)
    (l : τ/2 ≤ logOrder Y) (r : τ/2 ≤ Real.logb 2 Y.index) :
    D.Test τ (splitCost τ) (fun g => setwise _ Y (orientedAction D.axis s g)) := by
  cases s with
  | false =>
    exact split (D := D) (Y := Y) (strict_lower _ ((half_pos p).trans_le l))
      (strict_upper _ ((half_pos p).trans_le r)) l r
  | true =>
    have a : τ/2 ≤ logOrder (polar D.axis Y) := by rw [logOrder,polar_size]; exact r
    have b : τ/2 ≤ Real.logb 2 (polar D.axis Y).index := by rw [polar_index]; exact l
    exact change_test _ (split (D := D) (Y := polar D.axis Y)
      (strict_lower _ ((half_pos p).trans_le a))
      (strict_upper _ ((half_pos p).trans_le b)) a b) (polar_kept _ _)

end Slice

end QIso.FlagFrame

