import Quasigroup.FlagFrameMerge

/-! Count every proposed off-diagonal map and every possible isomorphism on a small quotient. No assumption on the characteristic enters the logarithmic bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
namespace Slice
variable (D : Slice B)

theorem fixed_count : Real.logb 2 (Nat.card (AddAut D.axis.V)) ≤ D.mass.val^2 :=
  Carry.linear_bits _

theorem maps (E : Slice B) :
    Nat.card (E.axis.V →+ D.axis.V) = (Nat.card D.axis.V)^E.axis.dim := by
  letI : Module (ZMod B.p) D.axis.V := inferInstanceAs (Module (ZMod D.axis.p) D.axis.V)
  letI : Module (ZMod B.p) E.axis.V := inferInstanceAs (Module (ZMod E.axis.p) E.axis.V)
  rw [Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv B.p).toEquiv,SmallIndex.card_hom,
    Nat.card_eq_fintype_card,ZMod.card,D.axis.size,← pow_mul,mul_comm]
  rfl

theorem merge_count (E : Slice B) :
    Real.logb 2 (Nat.card (E.axis.V →+ D.axis.V)) ≤ D.mass.val * E.mass.val := by
  rw [maps,logCount_pow,mul_comm D.mass.val]
  exact mul_le_mul_of_nonneg_right E.axis.dimension (axis_nonneg _)

end Slice

end QIso.FlagFrame

