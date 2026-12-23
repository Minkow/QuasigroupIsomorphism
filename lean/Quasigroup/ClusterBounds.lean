import Quasigroup.ClusterGap

/-! A single integer inequality controls all temporary names and the size of each list of observable outputs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper

structure Range (T t s d : ℕ) : Prop where
  types : 2 ≤ T
  long : 32*T^11 ≤ t
  hits : 2*s ≤ t
  top : t^8 ≤ d

namespace Range
variable {T t s d : ℕ} (h : Range T t s d)
include h

theorem small : width T + 2 ≤ t := by
  have a := h.long
  have b := h.types
  have c := Nat.pow_le_pow_right (show 0 < T by omega) (by decide : 4 ≤ 11)
  have r : 1 ≤ T^11 := Nat.pow_pos (by omega)
  unfold width
  omega

theorem long_enough : 3 ≤ t := by
  have a := h.long
  have b := h.types
  have r : 1 ≤ T^11 := Nat.pow_pos (by omega)
  omega

theorem below : T ≤ t := by
  have a := h.long
  have b := h.types
  have c := Nat.pow_le_pow_right (show 0 < T by omega) (by decide : 1 ≤ 11)
  rw [pow_one] at c
  omega

theorem input_count : names T t + 1 ≤ 2*T*t := temporary h.types h.small

theorem room : width T * t ≤ t^2 := by
  rw [sq]
  exact Nat.mul_le_mul_right _ (by have a := h.small; omega)

theorem square : t^2 ≤ d :=
  (Nat.pow_le_pow_right (by have a := h.long_enough; omega) (by decide : 2 ≤ 8)).trans h.top

theorem allowable {W : ℕ} (w : W ≤ T) : (names T t + 1) * W^10 ≤ d := calc
  _ ≤ 2*T*t*T^10 := Nat.mul_le_mul h.input_count (Nat.pow_le_pow_left w 10)
  _ = 2*T^11*t := by ring
  _ ≤ t*t := Nat.mul_le_mul_right _ (by have a := h.long; omega)
  _ ≤ d := by rw [← sq]; exact h.square

def output (T t s : ℕ) := width T + T*t + s

theorem output_bound : output T t s ≤ 3*T*t := by
  have a := h.small
  have b := h.hits
  have c := Nat.le_mul_of_pos_left t (show 0 < T by have e := h.types; omega)
  unfold output
  rw [mul_assoc 3]
  omega

theorem output_strict : output T t s * T < d := calc
  _ ≤ 3*T*t*T := Nat.mul_le_mul_right _ h.output_bound
  _ = 3*T^2*t := by ring
  _ < t*t := by
    have a := h.long
    have b := h.types
    have c := Nat.pow_le_pow_right (show 0 < T by omega) (by decide : 2 ≤ 11)
    have e : 1 ≤ T^11 := Nat.pow_pos (by omega)
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by have w := h.long_enough; omega)
  _ ≤ d := by rw [← sq]; exact h.square

end Range

end Paper
end QIso.Cluster

