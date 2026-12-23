import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith

/-! Local inequalities for binary tensor recursion. A free split
decreases one dimension strictly. A paid split of that dimension a
has at most p^(6a) cosets and leaves at most 3a/4 on each child. -/
set_option autoImplicit false
namespace QIso.Tensor.Budget
variable {p a b c t n : ℕ}

def nodes (p a b : ℕ) := p^(26*(a+b))

def Cut (p a c t : ℕ) :=
  c < a ∧ (t ≤ 1 ∨ (t ≤ p^(6*a) ∧ 4*c ≤ 3*a))

theorem smaller (h : Cut p a c t) : c+b < a+b := Nat.add_lt_add_right h.1 _

theorem price (hp : 2 ≤ p) (h : Cut p a c t) :
    4*t ≤ p^(26*(a-c)) := by
  have four : 4 ≤ p^2 := le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_left hp 2)
  rcases h with ⟨ht,k|⟨k,d⟩⟩
  · have e := Nat.mul_le_mul_left 4 k
    rw [mul_one] at e
    exact e.trans (four.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have e := Nat.mul_le_mul four k
  rw [← pow_add] at e
  exact e.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem pays (hp : 2 ≤ p) (h : Cut p a c t) :
    4*t*nodes p c b ≤ nodes p a b := by
  apply (Nat.mul_le_mul_right _ (price hp h)).trans
  unfold nodes
  rw [← pow_add,show 26*(a-c)+26*(c+b) = 26*(a+b) by have := h.1; omega]

theorem positive (hp : 2 ≤ p) (a b : ℕ) : 1 ≤ nodes p a b :=
  Nat.one_le_pow _ _ (by omega)

theorem combine (hp : 2 ≤ p) {i j : ℕ} (l : Cut p a i t) (r : Cut p a j t)
    (ht : 1 ≤ t) :
    1 + t*(nodes p i b + nodes p j b) ≤ nodes p a b := by
  have u := pays (b := b) hp l
  have v := pays (b := b) hp r
  have w : 1 ≤ t*nodes p i b := Nat.mul_pos ht (positive hp i b)
  rw [mul_assoc] at u v
  rw [mul_add]
  omega

theorem budget (hp : 2 ≤ p) {i j x y : ℕ} (l : Cut p a i t) (r : Cut p a j t)
    (ht : 1 ≤ t) (hx : x ≤ nodes p i b) (hy : y ≤ nodes p j b) :
    1 + t*(x+y) ≤ nodes p a b :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add hx hy)) _).trans
    (combine hp l r ht)

theorem total (hp : 2 ≤ p) (ha : a ≤ n) (hb : b ≤ n) : nodes p a b ≤ p^(52*n) :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem exchange (p a b : ℕ) : nodes p b a = nodes p a b := by
  rw [nodes,nodes,add_comm]

end QIso.Tensor.Budget
