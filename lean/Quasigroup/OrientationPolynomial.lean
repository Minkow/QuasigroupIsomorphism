import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.CharP.Lemmas

/-! Two integral polynomials and their reciprocals. Explicit
Bezout identities give separation over every field, including
when the polynomial has multiple roots. -/
set_option autoImplicit false
namespace QIso.BlockTest
universe u v w
variable {R : Type u} [Ring R]

inductive Shape
  | triple
  | four
  deriving DecidableEq

namespace Shape

def size : Shape → ℕ
  | triple => 3
  | four => 4

def forward : Shape → R → R
  | triple,x => x^3-x-1
  | four,x => x^4-x^2-x^2-x+1

def backward : Shape → R → R
  | triple,x => 1-x^2-x^3
  | four,x => 1-x^2-x^2-x^3+x^4

def left : Shape → R → R
  | triple,x => -x
  | four,x => -1-x-x-x+x^3

def right : Shape → R → R
  | triple,x => 1-x
  | four,x => 1+1+x+x-x^2-x^3

variable (a : Shape) (x : R)

theorem bezout : a.left x * a.forward x + a.right x * a.backward x = 1 := by
  cases a <;> simp only [left,right,forward,backward] <;> noncomm_ring

theorem at_one : a.forward (1 : R) = -1 ∧ a.backward (1 : R) = -1 := by
  cases a <;> constructor <;> simp only [forward,backward,one_pow] <;> noncomm_ring

theorem reciprocal {y : R} (e : x * y = 1) :
    a.backward x = x^a.size * a.forward y := by
  have xy (n : ℕ) : x^(n+1)*y = x^n := by rw [pow_succ,mul_assoc,e,mul_one]
  have cancel (i j : ℕ) : x^(i+j)*y^j = x^i := by
    induction j with
    | zero => rw [Nat.add_zero,pow_zero,mul_one]
    | succ j ih => rw [pow_succ' y,← mul_assoc,← Nat.add_assoc,xy,ih]
  have t := cancel 0 3
  have u := cancel 0 4
  have v := cancel 2 2
  norm_num at t u v
  cases a with
  | triple =>
    simp only [size,forward,backward,mul_sub,t,mul_one,xy 2]
  | four =>
    simp only [size,forward,backward,mul_add,mul_sub,u,v,mul_one,xy 3]

theorem raised (p e : ℕ) [Fact p.Prime] [CharP R p] :
    a.forward (x^(p^e)) = (a.forward x)^(p^e) := by
  have h := Commute.refl x
  cases a with
  | triple =>
    rw [forward,forward,sub_pow_char_pow_of_commute p e (Commute.one_right _),
      sub_pow_char_pow_of_commute p e (h.pow_left 3),one_pow,pow_right_comm _ 3]
  | four =>
    rw [forward,forward,add_pow_char_pow_of_commute p e (Commute.one_right _),
      sub_pow_char_pow_of_commute p e (((h.pow_left 4).sub_left (h.pow_left 2)).sub_left (h.pow_left 2)),
      sub_pow_char_pow_of_commute p e ((h.pow_pow 4 2).sub_left (h.pow_pow 2 2)),
      sub_pow_char_pow_of_commute p e (h.pow_pow 4 2),one_pow,pow_right_comm _ 4,
      pow_right_comm _ 2]

theorem retained (p e : ℕ) [Fact p.Prime] [CharP R p] (h : a.forward x = 0) :
    a.forward (x^(p^e)) = 0 := by
  rw [raised a x p e,h,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

end Shape
end QIso.BlockTest
