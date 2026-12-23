import Quasigroup.DistanceDegree

/-! The additive degree of a product is at most the sum of the degrees. The translated factor keeps its degree. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}

namespace Degree

theorem scale (u : Degree a f) (c : R) : Degree a (fun x => c * f x) := by
  induction a generalizing f with
  | zero => exact fun x h => congrArg (fun z => c*z) (u x h)
  | succ a ih =>
    intro h
    have t : fwdDiff h (fun x => c*f x) = fun x => c*fwdDiff h f x := by
      funext x
      exact (mul_sub c _ _).symm
    rw [t]
    exact ih (u h)

theorem mul (u : Degree a f) (v : Degree b g) :
    Degree (a+b) (fun x => f x*g x) := by
  induction a generalizing b f g with
  | zero =>
    rw [zero_add,show f = (fun _ => f 0) from funext (fun x => u.zero x _)]
    exact v.scale _
  | succ a ih =>
    induction b generalizing f g with
    | zero =>
      rw [show (fun x => f x*g x) = fun x => g 0 * f x by
        funext x; rw [v.zero x 0,mul_comm]]
      exact u.scale _
    | succ b jh =>
      intro h
      have eq : fwdDiff h (fun x => f x*g x) =
          fun x => fwdDiff h f x * g (x+h) + f x * fwdDiff h g x := by
        funext x
        simp only [fwdDiff,sub_mul,mul_sub]
        abel
      rw [eq]
      have w := ih (u h) (v.shift h)
      rw [show a+(b+1) = a+1+b by omega] at w
      exact w.add (jh u (v h))

theorem pow (u : Degree a f) (b : ℕ) : Degree (a*b) (fun x => f x^b) := by
  induction b with
  | zero => simpa using (const (X := X) 0 (1 : R))
  | succ b ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul u

theorem prod {I : Type w} (S : Finset I) (q : I → X → R) (u : ∀ i, Degree a (q i)) :
    Degree (a*S.card) (fun x => ∏ i ∈ S, q i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (const (X := X) 0 (1 : R))
  | @insert i S v ih =>
    simp only [card_insert_of_notMem v,prod_insert v,Nat.mul_succ]
    rw [Nat.add_comm]
    exact (u i).mul ih

end Degree

end QIso.Distance

