import Quasigroup.ClusterMargins
import Quasigroup.ClusterPanels

/-! Common threshold for the packing experiment, the smaller additive grid, and the ensuing sparse step. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper
open Filter Sampler
variable {d T p : ℕ}

structure Valid (T d : ℕ) (η : ℝ) : Prop where
  wide : Range T (rows d) (densityBits d) d
  cap : 16*T^3 < side d
  fit : 2*side d ≤ rows d
  loss : needed d T ≤ densityBits d
  short : (listCost T d : ℝ) + densityBits d < η*d/2

theorem valid :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 2 ≤ T → (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
    ∀ η : ℝ, 1 ≤ η*T → Valid T d η := by
  filter_upwards [limits,panel_limits,reserve,below_threshold] with d a b c e
  intro T ht w η z
  exact ⟨a T ht w,(b T ht w).1,(b T ht w).2,(c T w).2,e T w η z⟩

variable {η : ℝ} {W : ℕ} (h : Valid T d η)
include h

theorem names_allowed (w : W ≤ T) :
    (names T (rows d)+1)*W^10 ≤ d ∧ (panelNames T (side d)+1)*W^10 ≤ d :=
  ⟨h.wide.allowable w,panel_budget h.wide w h.fit⟩

theorem panel_max : (side d^2*2^densityBits d)^T < 2^d :=
  panel_threshold h.wide h.fit

theorem panel_entries {m : ℕ} (x : m ≤ 2^(d*T)) :
    m^(2*side d)*(side d^2*2^densityBits d) ≤ 2^(d*rows d^4) := by
  have e : 0 < width T := by
    have z : 0 < T := by have b := h.wide.types; omega
    unfold width
    positivity
  have g := h.wide.scan x (p := 2) (w := 2^densityBits d)
    (Nat.le_self_pow (by have b := h.wide.types; omega) _) le_rfl
  by_cases zero : m = 0
  · have y : 0 < side d := by have a := h.cap; omega
    rw [zero,zero_pow (by omega : 2*side d ≠ 0),zero_mul]
    exact Nat.zero_le _
  apply le_trans _ g
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pos_of_ne_zero zero)
    (h.fit.trans (Nat.le_add_right _ _)))
  apply Nat.mul_le_mul_right
  apply le_trans _ (Nat.le_mul_of_pos_left _ e)
  apply (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
  rw [← pow_mul,mul_comm (side d) 2]
  exact Nat.pow_le_pow_right (by decide) h.fit

end Paper
end QIso.Cluster

