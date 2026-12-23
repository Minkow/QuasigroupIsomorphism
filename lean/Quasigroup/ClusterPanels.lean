import Quasigroup.ClusterScale
import Quasigroup.ClusterGrid

/-! Both observed-set tests fit one budget. The shorter grid only needs a smaller choice of temporary names. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper
open Filter Sampler
variable {d T p : ℕ}

def panelNames (T t : ℕ) := 1+2*T*t
def panelCap (T W t : ℕ) := 4*W*(panelNames T t+1)

theorem panel_limits :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 2 ≤ T → (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
      16*T^3 < side d ∧ 2*side d ≤ rows d := by
  filter_upwards [limit (by norm_num : (0.004:ℝ) < 0.125) 2,
    limit (by norm_num : (0.000003:ℝ) < 1/256) 17,eventually_ge_atTop 1] with d u v hd
  have z : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  intro T a w
  constructor
  · have e : 16*T^3+1 ≤ 17*T^3 := by
      have r : 1 ≤ T^3 := Nat.pow_pos (by omega)
      omega
    refine Nat.lt_of_succ_le (e.trans (Nat.le_floor ?_))
    apply le_trans _ v.le
    push_cast
    rw [show (0.000003:ℝ) = 0.000001*(3:ℕ) by norm_num,
      Real.rpow_mul_natCast (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w 3) (by norm_num)
  apply Nat.le_floor
  push_cast
  exact (mul_le_mul_of_nonneg_left (side_bound z) (by norm_num : (0:ℝ) ≤ 2)).trans u.le

theorem panel_gap {t W j : ℕ} (a : 2 ≤ T) (h : 16*T^3 < t)
    (w : W ≤ T) (y : j ≤ T) : panelCap T W t*j < t^2 := by
  have e : 0 < t := by omega
  have q : panelNames T t+1 ≤ 4*T*t := by
    have z := Nat.mul_pos (show 0 < T by omega) e
    unfold panelNames
    rw [mul_assoc,mul_assoc]
    omega
  calc
    _ ≤ 4*T*(4*T*t)*T :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ w) q) y
    _ = 16*T^3*t := by ring
    _ < _ := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right h e

variable {s t : ℕ} (h : Range T t s d)
include h

theorem panel_budget {W g : ℕ} (w : W ≤ T) (v : 2*g ≤ t) :
    (panelNames T g+1)*W^10 ≤ d := by
  apply le_trans _ (h.allowable w)
  apply Nat.mul_le_mul_right
  unfold panelNames names
  rw [show 2*T*g=T*(2*g) by ring]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (v.trans (Nat.le_add_right _ _))) _) _

theorem panel_threshold {g : ℕ} (v : 2*g ≤ t) :
    (g^2*2^s)^T < 2^d := by
  have a : 0 < width T := by
    have x : 0 < T := by have b := h.types; omega
    unfold width
    positivity
  apply lt_of_le_of_lt _ (h.threshold (p := 2) (w := 2^s)
    (Nat.le_self_pow (by have b := h.types; omega) _) le_rfl)
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_right
  apply le_trans _ (Nat.le_mul_of_pos_left _ a)
  apply (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
  rw [← pow_mul,mul_comm g 2]
  exact Nat.pow_le_pow_right (by decide) v

end Paper
end QIso.Cluster

