import Quasigroup.PrimeCutsVolume
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Two numerical tests suffice when the volume is at most 2^(Ld), the order at most 2^(Ad²) and the cutoff rank is the ceiling of d/z. L, A and z may all vary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Clifford
universe u v w
variable {d z L A c l : ℕ}
set_option maxHeartbeats 480000

def rankCut (d z : ℕ) := (d+(z-1))/z
def allowance (A z : ℕ) := 2560*A*z^2

structure Parameters (c d z L A : ℕ) : Prop where
  positive : 0 < z
  size : 0 < L
  group : 0 < A
  index : max (costLog (L*d)) (max 35 c) * L * z^2 ≤ d
  rank : (16*costLog (A*d^2)+43)*z ≤ d

theorem rounded (h : 0 < z) : d ≤ rankCut d z * z ∧ rankCut d z * z < d+z := by
  unfold rankCut
  have a := Nat.div_add_mod (d+(z-1)) z
  rw [Nat.mul_comm z] at a
  have b := Nat.mod_lt (d+(z-1)) h
  omega

namespace Parameters
variable (P : Parameters c d z L A)
include P

theorem low : 16*costLog (A*d^2)+43 ≤ rankCut d z := by
  exact (Nat.le_div_iff_mul_le P.positive).mpr (P.rank.trans (Nat.le_add_right _ _))

theorem high : 43 ≤ rankCut d z := by have := P.low; omega

theorem small : L ≤ d := by
  let k := max (costLog (L*d)) (max 35 c)
  have a : 1 ≤ k := le_trans (by decide : 1 ≤ 35)
    ((le_max_left _ _).trans (le_max_right _ _))
  have b : 1 ≤ z^2 := Nat.one_le_pow _ _ P.positive
  calc
    L = 1*L*1 := by ring
    _ ≤ k*L*z^2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ a) b
    _ ≤ d := P.index

theorem order : L*d ≤ A*d^2 := by
  rw [sq]
  exact (Nat.mul_le_mul_right _ P.small).trans (Nat.le_mul_of_pos_left _ P.group)

theorem fit : cutoff c (L*d) ≤ (rankCut d z)^2 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2) P.positive)
  calc
    cutoff c (L*d)*z^2 = (max (costLog (L*d)) (max 35 c) * L * z^2)*d := by
      unfold cutoff; ring
    _ ≤ d^2 := by rw [sq d]; exact Nat.mul_le_mul_right _ P.index
    _ ≤ (rankCut d z)^2*z^2 := by
      rw [←mul_pow]
      exact Nat.pow_le_pow_left (rounded P.positive).1 _

theorem separation : (A*d^2)^8 < 2^((rankCut d z-14)/2) := by
  have a := P.low
  have b : A*d^2 < 2^costLog (A*d^2) := Nat.lt_log2_self
  apply (Nat.pow_lt_pow_left b (by decide : 8 ≠ 0)).trans_le
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Parameters

end QIso.PrimeCuts

