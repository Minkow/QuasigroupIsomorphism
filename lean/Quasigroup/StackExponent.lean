import Quasigroup.StackScript

/-! An integer fuel bound needs just the bit length of the order. The exponent bound multiplies by the per-node work only once. -/
set_option autoImplicit false
namespace QIso.Stack
open Finset
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

variable {D : Script X Y} {w : X → ℝ} {rel : Y → Z → Prop} {good : X → Z → Prop}
  {x : X} {n k : ℕ}

variable {s : Scale} {A B : State s}

def fuel (a n : ℕ) : ℕ := (2*a+9)*(n.log2+1)^2+1

theorem bits {n : ℕ} (h : 0 < n) : Real.logb 2 n ≤ (n.log2:ℝ)+1 := by
  have t : (n:ℝ) ≤ (2:ℝ)^(n.log2+1) := by exact_mod_cast Nat.lt_log2_self.le
  have c := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) t
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at c
  push_cast at c
  simpa using c

theorem cap_bound (s : Scale) : cap s ≤ (2*s.a+9)*s.d^2/s.z := by
  have t : (s.d+1)*(8*s.z) ≤ s.d^2 := by
    linarith [mul_le_mul_of_nonneg_right s.wide s.dpos.le,
      mul_le_mul_of_nonneg_right s.big s.zpos.le]
  unfold cap initial Scale.rate
  have z := s.zpos
  field_simp
  linarith [sq_nonneg s.d]

theorem enough_fuel {a n : ℕ} (m : 0 < n) (h : s.d = Real.logb 2 n) (c : s.a ≤ a) :
    cap s < (fuel a n : ℝ) := by
  have u : s.d ≤ (n.log2:ℝ)+1 := h.le.trans (bits m)
  have i := s.constant
  have d := s.dpos
  apply (cap_bound s).trans_lt
  have y : (2*s.a+9)*s.d^2 ≤ (2*(a:ℝ)+9)*(n.log2+1:ℝ)^2 := by gcongr
  unfold fuel
  push_cast
  exact lt_add_of_le_of_pos ((div_le_self (by positivity) s.positive).trans y) zero_lt_one

theorem cap_exponent {ε : ℝ} (e : 0 < ε) (t : ε ≤ 1/7)
    (p : s.z = (⌊s.d^ε⌋₊ : ℝ)) :
    cap s + s.a*s.d^2/s.z ≤ (6*s.a+18)*s.d^((2:ℝ)-ε) := by
  have v := (Budget.window s.big e.le t p).2.2.1
  have a := s.constant
  have z := s.zpos
  have d := s.dpos
  apply (add_le_add (cap_bound s) (le_refl _)).trans
  rw [← add_div,Real.rpow_sub d,Real.rpow_two,← mul_div_assoc]
  apply (div_le_div_iff₀ z (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_left v (show 0 ≤ (3*s.a+9)*s.d^2 by positivity)]

theorem Legal.work {ε c : ℝ} {p : X → Option (State s)} (H : Legal D p) (start : p x = none)
    (e : 0 < ε) (t : ε ≤ 1/7) (r : s.z = (⌊s.d^ε⌋₊ : ℝ))
    (z : 0 ≤ c) (node : c ≤ (2:ℝ)^(s.a*s.d^2/s.z)) (n : ℕ) :
    ((run D n x).nodes : ℝ)*c ≤ (2:ℝ)^((6*s.a+18)*s.d^((2:ℝ)-ε)) := by
  apply (mul_le_mul (H.nodes start n) node z (by positivity)).trans
  rw [← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (cap_exponent e t r)

end QIso.Stack

