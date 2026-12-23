import Quasigroup.JointOneTest
import Quasigroup.JointCharged
import Quasigroup.JointBaseTrack

/-! The one-test recursion, with a faithful base inherited from
the root. The time to process each node is separate from its call charge. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open Schreier CyclicScan
variable {Q} {s : Q.Input} {k q : ℕ}


abbrev Finish (p m k : ℕ) [Fact p.Prime] :=
  ∀ (Q : Problem.{u,v,w} p) (_ : Track.{u,t} p m Q.G) (_ : Q.Input),
    Q.Fits m → Q.Base k → Q.flip.Base k → ∀ v, Q.P.Solution v

def smallCall (s : Q.Input) (cap : Q.imageSize ≤ p^k) : Q.Charged :=
  singleCall (SmallSlot.complete Q.R Q.P s.val s.property (p^k) cap)

variable (finish : Finish.{u,v,w,t} p m k)

def directRun (Q : Problem.{u,v,w} p) (B : Track.{u,t} p m Q.G)
    (s : Q.Input) (f : Q.Fits m) : Q.Charged :=
  match decideSlot s k with
  | .small h => smallCall s h
  | .cut d => d.merge
    (fun r => directRun d.up (B.down d.H) r (d.toDivision.upper_fits f))
    (fun r => directRun d.down ((B.down d.H).down
      (d.toDivision.patch.through d.toDivision.invariant)) r (d.toDivision.lower_fits f))
  | .rigid a =>
    match decideSlot (Q := Q.flip) s k with
    | .small h => unswap (smallCall (Q := Q.flip) s h)
    | .cut d => unswap (d.merge
      (fun r => directRun d.up (B.down d.H) r (d.toDivision.upper_fits f.flip))
      (fun r => directRun d.down ((B.down d.H).down
        (d.toDivision.patch.through d.toDivision.invariant)) r (d.toDivision.lower_fits f.flip)))
    | .rigid b => singleCall (finish Q B s f a b)
termination_by Q.rank
decreasing_by
  · exact d.toDivision.smaller_upper
  · exact d.toDivision.smaller_lower
  · exact d.toDivision.smaller_upper.trans_eq Q.flip_rank
  · exact d.toDivision.smaller_lower.trans_eq Q.flip_rank

theorem directRun_correct (B : Track.{u,t} p m Q.G) (s : Q.Input) (f : Q.Fits m)
    (v : Q.M) : (directRun finish Q B s f v).calls ≤ (max 1 m)^2*p^(8*m) ∧
    ∀ g, Q.P.error g = v ↔ (directRun finish Q B s f v).reply.val.denotes g :=
  ⟨(directRun finish Q B s f v).within.trans
    (Direct.cap (Fact.out : p.Prime).two_le f.1 f.2),(directRun finish Q B s f v).reply.property⟩

end QIso.Tensor.Problem
