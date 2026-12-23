import Quasigroup.ClusterSlots

/-! Numerical margin after naming one translation per slope. The same rank cutoff and packing size as in the manuscript suffice. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper

def width (T : ℕ) := 16*T^4
def names (T t : ℕ) := 1 + T*(t + width T)
def slotCap (T W t : ℕ) := 4*W*(names T t+1)

variable {T W t s j : ℕ}

theorem temporary (p : 2 ≤ T) (h : width T + 2 ≤ t) :
    names T t + 1 ≤ 2*T*t := by
  have e := Nat.mul_le_mul_left T h
  rw [mul_add] at e
  unfold names
  rw [mul_add,mul_assoc]
  omega

theorem slots (p : 2 ≤ T) (h : width T + 2 ≤ t) (w : W ≤ T) (y : j ≤ T) :
    slotCap T W t*j ≤ 8*T^3*t := calc
  _ ≤ 4*T*(2*T*t)*T :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ w) (temporary p h)) y
  _ = _ := by ring

theorem gap (p : 2 ≤ T) (h : width T + 2 ≤ t) (w : W ≤ T) (y : j ≤ T)
    (rate : 2*s ≤ t) : s*width T + slotCap T W t*j < t*width T := by
  have z := Nat.mul_le_mul_right (width T) rate
  rw [mul_assoc] at z
  have a : 0 < t := by omega
  have b : 2*(slotCap T W t*j) < t*width T := calc
    _ ≤ 2*(8*T^3*t) := Nat.mul_le_mul_left _ (slots p h w y)
    _ < 2*(8*T^3*t)*T := lt_mul_of_one_lt_right (by positivity) (show 1 < T by omega)
    _ = t*width T := by unfold width; ring
  omega

end Paper
end QIso.Cluster

