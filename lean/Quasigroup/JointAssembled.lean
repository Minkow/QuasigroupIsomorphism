import Quasigroup.JointPanel
import Quasigroup.JointTrackedRecursion
import Quasigroup.SignedDisplayQuotient

/-! A recursion with structural inputs only at unsplit pairs.
The two hard tests precede the small-index restriction. The faithful base
is supplied once at the root and is inherited by both children. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

variable {Q} {k : ℕ}

def Stage.panel (A : Q.Stage m L) : Q.Panel m L := by
  letI := Q.xAction
  letI := Q.yAction
  exact ⟨A.H,A.price,A.test,A.law,A.chart.display⟩

abbrev Identify (pick : Choose.{u,v,w} p m k) (L : ℕ) :=
  ∀ (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m),
    Hard pick Q s f → Hard pick Q.flip s f.flip → Q.Panel m L

variable {pick : Choose.{u,v,w} p m k} (id : Identify pick L)

def lastStep : EndOn.{u,v,w,t} pick :=
  fun Q B s f a b => (id Q s f a b).solve B s

def byCoordinates (B : Track.{u,t} p m Q.G) (s : Q.Input) (f : Q.Fits m) : Q.Run :=
  withBase pick (lastStep id) Q B s f

theorem byCoordinates_correct (B : Track.{u,t} p m Q.G) (s : Q.Input) (f : Q.Fits m)
    (v : Q.M) :
    (byCoordinates id B s f v).calls ≤ p^(52*m) ∧
    ∀ g, Q.P.error g = v ↔ (byCoordinates id B s f v).reply.val.denotes g :=
  withBase_correct Q pick (lastStep id) B s f v

theorem leaf_counts (B : Track.{u,t} p m Q.G) (s : Q.Input) (f : Q.Fits m)
    (a : Hard pick Q s f) (b : Hard pick Q.flip s f.flip) (v : Q.M) :
    let A := id Q s f a b
    (lastStep id Q B s f a b v).val.number ≤ Nat.log2 (Nat.card Q.G) + (L-1) ∧
    (A.cut B s).kernel.generators.length ≤ 6*p^(3*m) ∧
    (A.cut B s).restrict.reps.length ≤ L ∧
    (A.generators B s).val.length ≤ 2*s.val.length*L :=
  ⟨(id Q s f a b).output B s v,(id Q s f a b).costs B s f⟩

end QIso.Tensor.Problem
