import Quasigroup.ClusterBounds

/-! A direct scan over all named arrays and every value in their fibers costs at most two to d times t to the fourth power. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper

namespace Range
variable {T t s d p w : ℕ}

theorem observations (base : p ≤ 2^T) (thin : w ≤ 2^s) :
    width T * p^t * w ≤ 2^output T t s := by
  unfold output
  rw [pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.pow_le_pow_left base _)) thin

variable (h : Range T t s d)
include h

theorem threshold (base : p ≤ 2^T) (thin : w ≤ 2^s) :
    (width T * p^t * w)^T < 2^d := by
  apply (Nat.pow_le_pow_left (observations base thin) T).trans_lt
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) h.output_strict

theorem depth : 5*T*t ≤ t^4 := calc
  _ ≤ 5*t*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.below)
  _ = 5*t^2 := by ring
  _ ≤ t^2*t^2 := Nat.mul_le_mul_right _ (by
    have a := Nat.pow_le_pow_left h.long_enough 2
    omega)
  _ = _ := by ring

theorem scan_exponent :
    d*T*(t+width T)+output T t s ≤ d*t^4 := by
  have a := h.small
  have v : 0 < d := lt_of_lt_of_le (Nat.pow_pos
    (show 0 < t by have z := h.long_enough; omega)) h.top
  calc
    _ ≤ d*T*(2*t)+d*(3*T*t) := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
      (h.output_bound.trans (Nat.le_mul_of_pos_left _ v))
    _ = d*(5*T*t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h.depth

theorem scan {m : ℕ} (points : m ≤ 2^(d*T)) (base : p ≤ 2^T) (thin : w ≤ 2^s) :
    m^(t+width T) * (width T * p^t * w) ≤ 2^(d*t^4) := by
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left points _) (observations base thin)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) h.scan_exponent

end Range

end Paper
end QIso.Cluster

