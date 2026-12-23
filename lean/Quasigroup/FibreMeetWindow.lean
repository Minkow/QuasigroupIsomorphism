import Quasigroup.FibreMeetMass
import Quasigroup.FibreScaleModel

/-! Charge two independent copies at the enlarged order. The increase is bounded separately in the order, the composition-factor allowance and the volume of all axes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeet
open Short Schreier Glue Equiv Carry AxisLift Factors
universe u
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 350000

variable {l m : List Axis.{u}}
open FibreScale KnownBoard Clifford PrimeCuts
variable {k : ℕ} (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)

include w top
theorem raised : 2*Real.logb 2 n ≤ Real.logb 2 (enlarge n ε) := by
  rw [log_eq]
  exact mul_le_mul_of_nonneg_right (by linarith [weight w top,Nat.cast_nonneg (α := ℝ) k])
    (by linarith [Entropy.Window.lg_ge w.core.big])

theorem order :
    2*(8*((k:ℝ)+1)*(costLog n:ℝ)^2 + (5*(Real.logb 2 n)^2 + Real.logb 2 n)) ≤
      5*(Real.logb 2 (enlarge n ε))^2 + Real.logb 2 (enlarge n ε) := by
  let D := Real.logb 2 n
  let z := (tableZ n ε : ℝ)
  have h : 1000*((k:ℝ)+16) ≤ z^7 := FibreScale.weight w top
  have v : 64*((k:ℝ)+1)+10 ≤ 5*(z^7)^2 := by nlinarith
  calc
    _ ≤ 2*(8*((k:ℝ)+1)*(2*D)^2 + (5*D^2 + D)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (rounding w) _) (by positivity)) le_rfl) (by norm_num)
    _ = (64*((k:ℝ)+1)+10)*D^2 + 2*D := by ring
    _ ≤ 5*(z^7)^2*D^2 + Real.logb 2 (enlarge n ε) :=
      add_le_add (mul_le_mul_of_nonneg_right v (sq_nonneg D)) (raised w top)
    _ = _ := by rw [log_eq]; unfold D z; ring

theorem mass :
    2*(8*((k:ℝ)+1)*(costLog n:ℝ) + KnownBoard.allowance n c ε) ≤
      KnownBoard.allowance (enlarge n ε) c (tune ε) := by
  let B := KnownBoard.allowance n c ε
  have b : 0 ≤ B := le_trans (by linarith [Entropy.Window.lg_ge w.core.big]) (unit w)
  have d := (rounding w).trans (mul_le_mul_of_nonneg_left (unit w) (by norm_num : (0:ℝ) ≤ 2))
  have v : 32*((k:ℝ)+1)+2 ≤ (tableZ n ε:ℝ)^7 := by linarith [FibreScale.weight w top]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left d
    (by positivity : 0 ≤ 8*((k:ℝ)+1))) le_rfl) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact (show 2*(8*((k:ℝ)+1)*(2*B)+B) = (32*((k:ℝ)+1)+2)*B by ring).trans_le
    ((mul_le_mul_of_nonneg_right v b).trans (times w))

end QIso.FibreMeet

