import Quasigroup.FlagFrameBasis

/-! Charge the determinant multiplier of the active factor just once. For point names even a single nonzero vector consumes at least the logarithm of the characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable (B : Axis.{u}) {m n d : ℕ} {τ : ℝ}
open Wiring.Copies Finset Concentration
open FlagBudget (pointCost splitCost)
variable {η : ℝ} {k : ℕ}

theorem name_cost {x : Fin m → B.V} (w : 0 < η*d)
    (u : LinearIndependent (ZMod B.p) x) (large : 1 ≤ m)
    (p : 0 < k) (cost : (k:ℝ) ≤ B.p*(2:ℝ)^(2*η*d*m)) :
    Real.logb 2 k ≤ pointCost (η*d) (logOrder (spanOf B x)) := by
  have a := length_price B u large
  have z : (B.p:ℝ) ≤ (2:ℝ)^logOrder (spanOf B x) :=
    (Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr B.prime.pos)).mp a.1
  refine (FlagBudget.scale p cost z).trans (add_le_add le_rfl ?_)
  rw [mul_assoc 2 η]
  exact mul_le_mul_of_nonneg_left a.2 (by positivity)

theorem split_cost (small : Real.logb 2 B.p ≤ η*d)
    (p : 0 < k) (cost : (k:ℝ) ≤ B.p*(2:ℝ)^(η^2*d^2/16)) :
    Real.logb 2 k ≤ splitCost (η*d) := by
  have z := (Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr B.prime.pos)).mp small
  rw [FlagBudget.splitCost,mul_pow]
  exact FlagBudget.scale p cost z

end QIso.FlagFrame

