import Quasigroup.OrientationPolynomial

/-! Distinguish two orientations by following powers on one
vector. Evaluation on a rectangular matrix and evaluation on
either side of a tensor obey the same rule. -/
set_option autoImplicit false
namespace QIso.BlockTest
universe u v w
variable {R : Type u} [Ring R]

namespace Shape
variable {S : Type v} [Ring S] {V : Type w} [AddCommGroup V]
    (a : Shape) {x : R} {y : S} (l : R →+ V) (r : S →+ V)
    (same : ∀ n : ℕ, l (x^n) = r (y^n))

include same
theorem forward_equal : l (a.forward x) = r (a.forward y) := by
  have one := same 0
  have t := same 1
  rw [pow_zero,pow_zero] at one
  rw [pow_one,pow_one] at t
  cases a <;> simp only [forward,map_sub,map_add,same,one,t]

theorem backward_equal : l (a.backward x) = r (a.backward y) := by
  have one := same 0
  rw [pow_zero,pow_zero] at one
  cases a <;> simp only [backward,map_sub,map_add,same,one]

theorem exclude (hx : a.forward x = 0) (hy : a.backward y = 0)
    (kill : ∀ u v, l v = 0 → l (u*v) = 0) : l 1 = 0 := by
  have e := a.backward_equal l r same
  rw [hy,map_zero] at e
  rw [← a.bezout x,map_add,hx,mul_zero,map_zero,zero_add,kill _ _ e]

theorem reverse_exclude (hx : a.backward x = 0) (hy : a.forward y = 0)
    (kill : ∀ u v, l v = 0 → l (u*v) = 0) : l 1 = 0 := by
  have e := a.forward_equal l r same
  rw [hy,map_zero] at e
  rw [← a.bezout x,map_add,hx,mul_zero,map_zero,add_zero,kill _ _ e]

omit same
theorem fixed_forward (hx : a.forward x = 0) (fixed : ∀ n : ℕ, l (x^n) = l 1) :
    l 1 = 0 := by
  have eq := a.forward_equal l l (x := x) (y := 1) (by simpa only [one_pow] using fixed)
  rw [hx,(a.at_one).1,map_zero,map_neg,eq_comm,neg_eq_zero] at eq
  exact eq

theorem fixed_backward (hx : a.backward x = 0) (fixed : ∀ n : ℕ, l (x^n) = l 1) :
    l 1 = 0 := by
  have eq := a.backward_equal l l (x := x) (y := 1) (by simpa only [one_pow] using fixed)
  rw [hx,(a.at_one).2,map_zero,map_neg,eq_comm,neg_eq_zero] at eq
  exact eq

end Shape
end QIso.BlockTest
