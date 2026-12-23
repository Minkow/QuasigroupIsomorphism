import Quasigroup.ShortList
import Mathlib.Tactic.Ring

/-! An integer potential bound. A block of 2b choices costs at most a factor two. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t

theorem linear_correction {d k : ℕ} (h : k ≤ d) :
    (d+1)^k * (d-k) ≤ d^k*d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hl : (d+1)*(d-(k+1)) ≤ d*(d-k) := calc
      _ = d*(d-(k+1)) + (d-(k+1)) := by ring
      _ ≤ d*(d-(k+1)) + d := Nat.add_le_add_left (Nat.sub_le _ _) _
      _ = d*(d-(k+1)+1) := by ring
      _ = _ := by rw [show d-(k+1)+1 = d-k by omega]
    rw [pow_succ,pow_succ,mul_assoc]
    calc
      _ ≤ (d+1)^k * (d*(d-k)) := Nat.mul_le_mul_left _ hl
      _ = ((d+1)^k*(d-k))*d := by ring
      _ ≤ (d^k*d)*d := Nat.mul_le_mul_right _ (ih (by omega))

theorem block_growth {b : ℕ} (hb : 0 < b) :
    (4*b+1)^(2*b) ≤ 2*(4*b)^(2*b) := by
  have hh := linear_correction (d := 4*b) (k := b) (by omega)
  rw [show 4*b-b=3*b by omega,← mul_assoc,← mul_assoc] at hh
  have h := Nat.le_of_mul_le_mul_right hh hb
  rw [mul_comm 2 b,pow_mul,pow_mul]
  apply Nat.le_of_mul_le_mul_right (c := 9) _ (by decide)
  calc
    _ = ((4*b+1)^b * 3)^2 := by ring
    _ ≤ ((4*b)^b * 4)^2 := Nat.pow_le_pow_left h 2
    _ = 16 * ((4*b)^b)^2 := by ring
    _ ≤ 18 * ((4*b)^b)^2 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem block_iterate {b q : ℕ} (hb : 0 < b) :
    (4*b+1)^(2*b*q) ≤ 2^q * (4*b)^(2*b*q) := by
  rw [pow_mul, pow_mul (4*b),← mul_pow]
  exact Nat.pow_le_pow_left (block_growth hb) q

def bits (m : ℕ) := m.log2 + 1

theorem ceiling (m : ℕ) : m < 2^bits m := Nat.lt_log2_self

theorem fit {m r : ℕ} (h : 2^r ≤ m) : r < bits m := by
  by_contra! e
  exact (ceiling m).not_ge ((Nat.pow_le_pow_right (by decide) e).trans h)

end QIso.Sampler

