import Quasigroup.SliceLiftAtlas
import Quasigroup.SliceLiftPack
import Mathlib.Tactic.Linarith

/-! Choose one width from the logarithmic bound alone. The inequalities are uniform over all selected factors and all coefficient primes. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Planes.PlanarSL Matrix
universe u v w
variable {K : Type v} [Field K] {p m r l : ℕ} [Fact p.Prime]
set_option maxHeartbeats 800000

open Separation
variable {a b : ℕ} {W : Type u} [Group W] (d : InnerLayer.Test W p a b)
theorem exists_width (a : ℕ) : ∃ r : ℕ, 3 ≤ r ∧ 2*a < r^3 :=
  ⟨2*a+3,by omega,lt_of_lt_of_le (by omega : 2*a < 2*a+3) (Nat.le_self_pow (by decide) _)⟩

def width (a : ℕ) := Nat.find (exists_width a)

theorem width_spec (a : ℕ) : 3 ≤ width a ∧ 2*a < width a ^ 3 := Nat.find_spec (exists_width a)

omit [Fact p.Prime] in
theorem ample (large : 256*(b+1)^3 < a) : 16*(b+1) < d.m := by
  by_contra! e
  have low := (d.ratio.trans (Nat.mul_le_mul_right b (Nat.pow_le_pow_left e 2)))
  nlinarith [Nat.zero_le b,Nat.zero_le (b^2),Nat.zero_le (b^3)]

omit [Fact p.Prime] in
theorem fit (large : 256*(b+1)^3 < a) : 6 * width a ≤ 4 * d.m := by
  have high := ample d large
  let r := d.m / 2
  have m : d.m ≤ 3*r := by unfold r; omega
  have n : 2*b < r := by unfold r; omega
  have h : 3 ≤ r := by unfold r; omega
  have low := d.ratio.trans (Nat.mul_le_mul_right b (Nat.pow_le_pow_left m 2))
  have aux := Nat.mul_lt_mul_of_pos_left n (show 0 < r^2 from Nat.pow_pos (by omega))
  have gt : 2*a < r^3 := by nlinarith
  have lim : width a ≤ r := Nat.find_min' (exists_width a) ⟨h,gt⟩
  unfold r at lim
  omega

end QIso.SliceLift

