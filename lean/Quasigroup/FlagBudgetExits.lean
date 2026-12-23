import Quasigroup.FlagBudgetPotential

/-! The active credit pays the determinant factor in both cases. Naming an entire space and naming in the dual are included. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagBudget
universe u v w
variable {τ x y z t c : ℝ} {a b d k n : ℕ}

def pointCost (τ x : ℝ) := x+2*τ*x
def splitCost (τ : ℝ) := τ+τ^2/16

theorem whole (p : 4 ≤ τ) (m : 1 ≤ x) :
    fixedCost τ x + pointCost τ x + 1 ≤ 22*τ*x := by
  unfold pointCost
  nlinarith [(fixed_bounds p m).2,mul_nonneg (show 0 ≤ τ-4 by linarith)
    (show 0 ≤ x by linarith)]

theorem partial_name (p : 4 ≤ τ) (m : 1 ≤ x) (y : ℝ) :
    fixedCost τ x + liveCost τ y + pointCost τ x + 1 ≤ liveCost τ (x+y) := by
  have j : max 0 (y-τ/2) ≤ max 0 (x+y-τ/2) :=
    max_le_max le_rfl (by linarith)
  unfold liveCost
  linarith [whole p m,mul_le_mul_of_nonneg_left j (by linarith : 0 ≤ τ)]

theorem balance (p : 4 ≤ τ) (l : τ/2 ≤ x) (r : τ/2 ≤ y) :
    liveCost τ x + liveCost τ y + splitCost τ + 1 ≤ liveCost τ (x+y) := by
  unfold liveCost splitCost
  rw [max_eq_right (sub_nonneg.mpr l),max_eq_right (sub_nonneg.mpr r),
    max_eq_right (by linarith : 0 ≤ x+y-τ/2)]
  nlinarith [sq_nonneg (τ-4)]

theorem log_limit (p : 0 < k) (u : (k:ℝ) ≤ (2:ℝ)^t) : Real.logb 2 k ≤ t :=
  (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (Nat.cast_pos.mpr p)).mpr u

theorem scale (p : 0 < k) (h : (k:ℝ) ≤ x*(2:ℝ)^y) (w : x ≤ (2:ℝ)^z) :
    Real.logb 2 k ≤ z+y := by
  apply log_limit p
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact h.trans (mul_le_mul_of_nonneg_right w (by positivity))

end QIso.FlagBudget

