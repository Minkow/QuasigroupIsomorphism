import Quasigroup.TensorFrontier

/-! Recursive tensor solver relative to the simultaneous terminal
case. The two tests in a node share the same rank budget. Each
recursive call is on a strict decrease, even for a one-coset split. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable {Q : Problem.{u,v,w} p} {s : Q.Input}
open Schreier CyclicScan

variable {m k : ℕ}

abbrev Terminal (pick : Choose.{u,v,w} p m k) :=
  ∀ (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m),
    Hard pick Q s f → Hard pick Q.flip s f.flip → ∀ v, Q.P.Solution v

variable (pick : Choose.{u,v,w} p m k) (finish : Terminal pick)

def recurse (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m) : Q.Run :=
  match inspect pick s f with
  | .small h => Q.small s (p^k) h
  | .divide d => d.join
    (fun t => recurse d.upper t (d.upper_fits f))
    (fun t => recurse d.lower t (d.lower_fits f))
  | .hard h =>
    match inspect (Q := Q.flip) pick s f.flip with
    | .small e => Q.unflip (Q.flip.small s (p^k) e)
    | .divide d => Q.unflip (d.join
      (fun t => recurse d.upper t (d.upper_fits f.flip))
      (fun t => recurse d.lower t (d.lower_fits f.flip)))
    | .hard e => fun v =>
      Q.P.single v (Budget.positive (Fact.out : p.Prime).two_le _ _) (finish Q s f h e v)
termination_by Q.rank
decreasing_by
  · exact d.smaller_upper
  · exact d.smaller_lower
  · exact d.smaller_upper.trans_eq Q.flip_rank
  · exact d.smaller_lower.trans_eq Q.flip_rank

theorem recursive_correct (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m) (v : Q.M) :
    (recurse pick finish Q s f v).calls ≤ p^(52*m) ∧
    ∀ g, Q.P.error g = v ↔ (recurse pick finish Q s f v).reply.val.denotes g :=
  Q.direct m f.1 f.2 (recurse pick finish Q s f) v

end Problem
end QIso.Tensor
