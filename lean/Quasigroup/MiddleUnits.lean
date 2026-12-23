import Quasigroup.SummandForced
import Mathlib.Data.Nat.Sqrt

/-! A single integer g fixes the thresholds. The j-th exponent is W to the j times g. Only adjacent-level comparisons are used in the proof. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}

def level (W g j : ℕ) := W^j*g
def scale (W d : ℕ) := d/W^16
def restarts (W : ℕ) := 2*W^16
def side (W g : ℕ) := Nat.sqrt (level W g 9)
def shifts (W g : ℕ) := 2 * level W g 6

structure Width (W g : ℕ) : Prop where
  large : 1048576 ≤ W
  positive : 1 ≤ g

@[simp] theorem base (W g : ℕ) : level W g 0 = g := by simp [level]

theorem times (W g j : ℕ) : W*level W g j = level W g (j+1) := by
  rw [level,level,pow_succ',mul_assoc]

theorem depth (W g : ℕ) : W*g = level W g 1 := by simp [level]

namespace Width
variable (h : Width W g)
include h

theorem one : 1 ≤ W := by have := h.large; omega

theorem monotone (v : j ≤ k) : level W g j ≤ level W g k :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h.one v)

theorem up (j : ℕ) : g ≤ level W g j :=
  (base _ _).symm.le.trans (h.monotone (Nat.zero_le _))

theorem pos (j : ℕ) : 1 ≤ level W g j := h.positive.trans (h.up j)

theorem capacity (v : j < k) (z : a ≤ 1048576) : a*level W g j ≤ level W g k := by
  apply (Nat.mul_le_mul_right _ (z.trans h.large)).trans
  rw [times]
  exact h.monotone v

theorem gt (v : j < k) : level W g j < level W g k := by
  have := h.pos j
  have := h.capacity v (by decide : 2 ≤ 1048576)
  omega

theorem cost (v : j < k) : W*level W g j ≤ level W g k := by
  rw [times]
  exact h.monotone v

theorem Wle : W ≤ level W g 1 :=
  (Nat.le_mul_of_pos_right _ h.positive).trans_eq (depth _ _)

end Width

end QIso.Middle

