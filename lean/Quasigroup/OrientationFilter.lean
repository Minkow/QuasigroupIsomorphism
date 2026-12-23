import Quasigroup.SeparatePowers

/-! A polynomial which keeps the forward orientation and kills
the backward and trivial ones. The transfer lemma uses just an
equality between two scalar sequences of powers. -/
set_option autoImplicit false
namespace QIso.BlockTest
universe u v w
variable {R : Type u} [Ring R]

namespace Shape
variable {S : Type v} [Ring S] {V : Type w} [AddCommGroup V]
    (a : Shape) {x : R} {y : S}

def keep (x : R) := (1+a.forward x)*(a.right x*a.backward x)

theorem keep_forward (h : a.forward x = 0) : a.keep x = 1 := by
  have e := a.bezout x
  rw [h,mul_zero,zero_add] at e
  rw [keep,h,add_zero,one_mul,e]

theorem keep_backward (h : a.backward x = 0) : a.keep x = 0 := by
  rw [keep,h,mul_zero,mul_zero]

theorem keep_one : a.keep (1 : R) = 0 := by
  rw [keep,(a.at_one).1,add_neg_cancel,zero_mul]

variable (l : R →+ V) (r : S →+ V) (same : ∀ n : ℕ, l (x^n) = r (y^n))

include same

theorem right_equal : l (a.right x) = r (a.right y) := by
  have one := same 0
  have t := same 1
  rw [pow_zero,pow_zero] at one
  rw [pow_one,pow_one] at t
  cases a <;> simp only [right,map_sub,map_add,same,one,t]

theorem times (n m : ℕ) :
    (l.comp (AddMonoidHom.mulLeft (x^n))) (x^m) =
    (r.comp (AddMonoidHom.mulLeft (y^n))) (y^m) := by
  change l (x^n*x^m) = r (y^n*y^m)
  rw [←pow_add,←pow_add,same]

theorem pair_equal (n : ℕ) :
    l (x^n*(a.right x*a.backward x)) = r (y^n*(a.right y*a.backward y)) := by
  have h (i : ℕ) :
      (l.comp (AddMonoidHom.mulRight (a.backward x))) (x^i) =
      (r.comp (AddMonoidHom.mulRight (a.backward y))) (y^i) :=
    a.backward_equal _ _ (times l r same i)
  rw [←mul_assoc,←mul_assoc]
  exact a.right_equal _ _ (times _ _ h n)

theorem keep_equal : l (a.keep x) = r (a.keep y) := by
  have h (i : ℕ) :
      (l.comp (AddMonoidHom.mulRight (a.right x*a.backward x))) (x^i) =
      (r.comp (AddMonoidHom.mulRight (a.right y*a.backward y))) (y^i) :=
    a.pair_equal l r same i
  have h0 := a.pair_equal l r same 0
  rw [pow_zero,pow_zero,one_mul,one_mul] at h0
  rw [keep,keep,add_mul,add_mul,one_mul,one_mul,map_add,map_add,h0]
  exact congrArg (_ + ·) (a.forward_equal _ _ h)

end Shape
end QIso.BlockTest
