import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.Ring

/-! Binary powers with reduction at each step. This avoids writing
down a polynomial of degree equal to the field size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FieldRoot
open Polynomial Module
universe u v w
variable {K : Type u} [Field K]

def steps (f a : K[X]) : ℕ → ℕ → K[X]
  | 0, _ => 1 % f
  | k+1, n => ((steps f a k (n/2))^2 * a^(n%2)) % f

theorem reduce (f a : K[X]) : f ∣ a - a % f := by
  rw [EuclideanDomain.mod_eq_sub_mul_div,sub_sub_cancel]
  exact dvd_mul_right _ _

theorem valid (f a : K[X]) (k n : ℕ) (fuel : n < 2^k) :
    f ∣ a^n - steps f a k n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at fuel
    rw [show n = 0 from by omega,pow_zero,steps]
    exact reduce f _
  | succ k ih =>
    have h : n/2 < 2^k := by rw [pow_succ] at fuel; omega
    let t := steps f a k (n/2)
    let s := a^(n/2)
    have d : f ∣ s^2 - t^2 := by
      rw [sq_sub_sq]
      exact dvd_mul_of_dvd_right (ih _ h) _
    have e : a^n = s^2 * a^(n%2) := by
      unfold s
      rw [← pow_mul,← pow_add,Nat.mul_comm _ 2,Nat.div_add_mod]
    rw [e,steps]
    have part := dvd_mul_of_dvd_left d (a^(n%2))
    rw [sub_mul] at part
    have w := dvd_add part (reduce f (t^2 * a^(n%2)))
    rw [sub_add_sub_cancel] at w
    exact w

def power (f a : K[X]) (n : ℕ) := steps f a (n.log2+1) n

theorem congruent (f a : K[X]) (n : ℕ) : f ∣ a^n - power f a n :=
  valid _ _ _ _ Nat.lt_log2_self

theorem size {f : K[X]} (pos : f.natDegree ≠ 0) (a : K[X]) (n : ℕ) :
    (power f a n).natDegree < f.natDegree := by
  rw [power,steps]
  exact natDegree_mod_lt _ pos

theorem value {f : K[X]} {x : K} (h : f.IsRoot x) (a : K[X]) (n : ℕ) :
    eval x (power f a n) = (eval x a)^n := by
  have t := eval_eq_zero_of_dvd_of_eval_eq_zero (congruent f a n) h.eq_zero
  rw [eval_sub,eval_pow,sub_eq_zero] at t
  exact t.symm

end QIso.FieldRoot
