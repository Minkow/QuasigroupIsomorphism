import Quasigroup.FibreScaleRoom

/-! Bound the enlarged cover order without increasing its matrix volume. The contribution of a new kernel is measured at the original order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
variable (w : Ready n c ε)
include w
variable (top : k ≤ tableZ n ε ^ 6)
include top

omit top in
theorem rounding : (costLog n:ℝ) ≤ 2*Real.logb 2 n :=
  (PrimeCuts.cost_upper (by have := w.core.big; omega)).trans
    (by linarith [Entropy.Window.lg_ge w.core.big])

theorem order :
    8*((k:ℝ)+1)*(costLog n:ℝ)^2 + (5*(Real.logb 2 n)^2 + Real.logb 2 n) ≤
      5*(Real.logb 2 (enlarge n ε))^2 + Real.logb 2 (enlarge n ε) := by
  let D := Real.logb 2 n
  let z := (tableZ n ε : ℝ)
  have w₁ : 1000*((k:ℝ)+16) ≤ z^7 := weight w top
  have u : 32*((k:ℝ)+1)+5 ≤ 5*(z^7)^2 := by nlinarith
  rw [←add_assoc]
  refine add_le_add ?_ (higher w)
  rw [log_eq]
  calc
    _ ≤ 8*((k:ℝ)+1)*(2*D)^2 + 5*D^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (rounding w) _) (by positivity)) le_rfl
    _ = (32*((k:ℝ)+1)+5)*D^2 := by ring
    _ ≤ 5*(z^7)^2*D^2 := mul_le_mul_of_nonneg_right u (sq_nonneg D)
    _ = 5*(z^7*D)^2 := by ring

end QIso.FibreScale

