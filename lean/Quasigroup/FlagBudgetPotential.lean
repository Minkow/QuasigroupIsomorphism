import Quasigroup.StackCorrect
import Quasigroup.StackCount

/-! Each active quotient pays for one of three ways of fixing or splitting it. Compression of a short pair of fixed quotients has its own exact local credit. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagBudget
universe u v w
variable {τ x y z t c : ℝ} {a b d k n : ℕ}

def fixedCost (τ x : ℝ) := 1 + max 0 (x*(2*τ-x)/2)
def liveCost (τ x : ℝ) := 22*τ*x + τ*max 0 (x-τ/2)

theorem fixed_bounds (p : 4 ≤ τ) (m : 1 ≤ x) :
    0 ≤ fixedCost τ x ∧ fixedCost τ x ≤ 1+τ*x := by
  unfold fixedCost
  constructor
  · linarith [le_max_left (0:ℝ) (x*(2*τ-x)/2)]
  have u : max 0 (x*(2*τ-x)/2) ≤ τ*x :=
    max_le (by nlinarith) (by nlinarith [sq_nonneg x])
  linarith

theorem live_bounds (p : 4 ≤ τ) (m : 1 ≤ x) :
    22*τ*x ≤ liveCost τ x ∧ liveCost τ x ≤ 23*τ*x := by
  have a : 0 ≤ τ := by linarith
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg a (le_max_left _ _))
  have u : max 0 (x-τ/2) ≤ x := max_le (by linarith) (by linarith)
  unfold liveCost
  linarith [mul_le_mul_of_nonneg_left u a]

theorem small (p : 4 ≤ τ) (m : 1 ≤ x) (l : x ≤ 20*τ) :
    fixedCost τ x + x^2 + 1 ≤ liveCost τ x := by
  nlinarith [(fixed_bounds p m).2,(live_bounds p m).1,
    mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ x by linarith)]

theorem join (m : 1 ≤ x) (n : 1 ≤ y) (l : x+y ≤ 2*τ) :
    fixedCost τ (x+y) + x*y + 1 = fixedCost τ x + fixedCost τ y := by
  have h (z : ℝ) (a : 1 ≤ z) (b : z ≤ 2*τ) :
      fixedCost τ z = 1 + z*(2*τ-z)/2 :=
    congrArg (1+·) (max_eq_right
      (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr b)) (by norm_num)))
  rw [h _ (by linarith : 1 ≤ x+y) l,h _ m (by linarith),h _ n (by linarith)]
  ring

end QIso.FlagBudget

