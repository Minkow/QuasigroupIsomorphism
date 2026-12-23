import Quasigroup.FlagFrameTest

/-! Fix a span at the lower end or its paired quotient at the upper end. Full spans are handled by locking the whole interval. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}
namespace Slice
variable {D : Slice B}
variable {Y : AddSubgroup D.axis.V}
open FlagBudget (pointCost splitCost)
variable {t : ℝ}

theorem lower_test (nz : ⊥ < Y) :
    D.Test τ (pointCost τ (logOrder Y)) (Fixes Y) := by
  by_cases h : Y = ⊤
  · subst Y
    rw [logOrder,Nat.card_congr (AddSubgroup.topEquiv (G := D.axis.V)).toEquiv]
    exact lock (.all _) (fun _ v => fixes_all v)
  have ne : Y < ⊤ := lt_top_iff_ne_top.mpr h
  rw [← D.low_bits nz]
  refine pair_test nz ne false true (.left _ _) ?_
  intro g h
  rw [fixed_iff,active_iff,← fixes_lower h nz]
  exact ⟨And.left,fun t => ⟨t,t.stable.upper,h.upper⟩⟩

theorem upper_test (ne : Y < ⊤) :
    D.Test τ (pointCost τ (Real.logb 2 Y.index)) (Rigid Y) := by
  by_cases h : Y = ⊥
  · subst Y
    rw [AddSubgroup.index_bot]
    exact lock (.all _) (fun _ v => rigid_all v)
  have nz : ⊥ < Y := bot_lt_iff_ne_bot.mpr h
  rw [← D.high_bits ne]
  refine pair_test nz ne true false ?_ ?_
  · have e : FlagBudget.plus (D.low nz).mass (D.high ne).mass =
        FlagBudget.plus (D.high ne).mass (D.low nz).mass := Subtype.ext (add_comm _ _)
    rw [e]
    exact .right _ _
  intro g h
  rw [active_iff,fixed_iff,← fixes_upper h ne]
  exact ⟨And.right,fun t => ⟨⟨h.lower,t.stable.lower⟩,t⟩⟩

end Slice

end QIso.FlagFrame

