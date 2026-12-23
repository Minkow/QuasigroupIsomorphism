import Quasigroup.JointBaseTrack

/-! Keep the base of a faithful action through both halves of each
split, including the stabilizer returned by a quotient hit. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

variable {k : ℕ}

abbrev EndOn (pick : Choose.{u,v,w} p m k) :=
  ∀ (Q : Problem.{u,v,w} p) (_ : Track.{u,t} p m Q.G) (s : Q.Input) (f : Q.Fits m),
    Hard pick Q s f → Hard pick Q.flip s f.flip → ∀ v, Q.P.Solution v

variable (pick : Choose.{u,v,w} p m k) (finish : EndOn.{u,v,w,t} pick)

def withBase (Q : Problem.{u,v,w} p) (B : Track.{u,t} p m Q.G) (s : Q.Input)
    (f : Q.Fits m) : Q.Run :=
  match inspect pick s f with
  | .small h => Q.small s (p^k) h
  | .divide d => d.join
    (fun r => withBase d.upper (B.down d.H) r (d.upper_fits f))
    (fun r => withBase d.lower ((B.down d.H).down (d.patch.through d.invariant))
      r (d.lower_fits f))
  | .hard h =>
    match inspect (Q := Q.flip) pick s f.flip with
    | .small e => Q.unflip (Q.flip.small s (p^k) e)
    | .divide d => Q.unflip (d.join
      (fun r => withBase d.upper (B.down d.H) r (d.upper_fits f.flip))
      (fun r => withBase d.lower ((B.down d.H).down (d.patch.through d.invariant))
        r (d.lower_fits f.flip)))
    | .hard e => fun v =>
      Q.P.single v (Budget.positive (Fact.out : p.Prime).two_le _ _) (finish Q B s f h e v)
termination_by Q.rank
decreasing_by
  · exact d.smaller_upper
  · exact d.smaller_lower
  · exact d.smaller_upper.trans_eq Q.flip_rank
  · exact d.smaller_lower.trans_eq Q.flip_rank

theorem withBase_correct (B : Track.{u,t} p m Q.G) (s : Q.Input) (f : Q.Fits m)
    (v : Q.M) :
    (withBase pick finish Q B s f v).calls ≤ p^(52*m) ∧
    ∀ g, Q.P.error g = v ↔ (withBase pick finish Q B s f v).reply.val.denotes g :=
  Q.direct m f.1 f.2 (withBase pick finish Q B s f) v

end QIso.Tensor.Problem
