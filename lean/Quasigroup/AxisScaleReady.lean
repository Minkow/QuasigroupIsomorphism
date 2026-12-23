import Quasigroup.AxisScaleParameter

/-! The original readiness assumptions imply the numerical window and both prime-cut requirements, even at coefficient z to the eighth power. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Clifford PrimeCuts
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 18200
set_option synthInstance.maxHeartbeats 307000

variable (w : FibreScale.Ready n c ε)
include w

theorem window :
    Window (costLog n) (tableZ n ε) (tableZ n ε ^ 8) := by
  refine ⟨(by decide : 20000000 ≤ 10^36).trans w.core.ready.largeZ,?_,
    Nat.pow_pos (FibreLink.positive w.toReady),le_rfl⟩
  exact_mod_cast w.core.ready.fit.trans (KnownBoard.log_upper w.core.big)

theorem rounded :
    Real.logb 2 (costLog n) ≤ 1+(tableZ n ε:ℝ) := by
  have h : 0 < (costLog n:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) h (FibreScale.rounding w)).trans ?_
  have u := Entropy.Window.lg_ge w.core.big
  rw [Real.logb_mul (by norm_num) (by linarith : Real.logb 2 n ≠ 0),
    Real.logb_self_eq_one (by norm_num)]
  exact add_le_add le_rfl w.core.logs

theorem parameters :
    Parameters c (costLog n) (tableZ n ε) 2 (tableZ n ε ^ 8) := by
  have e := (w.core.setup.budget.inputs 10 10 (by decide) (KnownBoard.fits n ε)
    (KnownBoard.fits n ε)).1
  exact ⟨e.positive,e.size,(window w).pos,e.index,rank (window w) (rounded w)⟩

end QIso.AxisScale

