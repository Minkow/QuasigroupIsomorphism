import Quasigroup.JointThirdList
import Quasigroup.JointClassical
import Quasigroup.JointActive
import Quasigroup.JointEncounter
import Quasigroup.JointDirect

/-! A structural hypothesis in Prop suffices to identify the computed group. The coordinate routine sees its generators and needs no generator list for the active subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

structure Decoder (p m k c : ℕ) [Fact p.Prime] where
  high : 20*m ≤ k
  cost : 1 ≤ c
  theory : ∀ Q : Problem.{u,v,w} p, Q.Fits m → Q.Base k → Q.EnvelopeCriterion
  read : ∀ (Q : Problem.{u,v,w} p) (_ : Q.Fits m) (_ : Q.Base k)
    (A : Q.Anchor) (_ : A.Ready m k) (S : Twins.Generators A.R),
    S.list.length ≤ Q.rounds → A.Active m c

namespace Decoder
variable (D : Decoder.{u,v,w} p m k c) {Q} (s : Q.Input) (f : Q.Fits m) (a : Q.Base k)

def active : ((D.theory Q f a).anchor s a f D.high).Active m c :=
  let T := D.theory Q f a
  D.read Q f a _ ((T.anchor s a f D.high).ready a f D.high) (T.generators s a f D.high) (T.length s a f D.high)

def side : Q.SideProfile m (p^(5*m)) (p^(c*m)) :=
  let T := D.theory Q f a
  (T.anchor s a f D.high).profile a f D.high D.cost ((D.active s f a).natural (T.generators s a f D.high))

theorem side_size : (D.side s f a).gen.list.length ≤ 2*Q.rounds*p^(c*m) :=
  let T := D.theory Q f a
  ((D.active s f a).count (T.generators s a f D.high)).2.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (T.length s a f D.high)))

abbrev Transport :=
  ∀ (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m) (a : Q.Base k) (b : Q.flip.Base k),
    Q.Link (D.side s f a) (D.side (Q := Q.flip) s f.flip b)

variable (b : Q.flip.Base k) (d : D.Transport)

def model : Q.Exhibited m (p^(5*m)*p^(5*m)*(p^(c*m)*p^(c*m))) :=
  Q.encounter s (D.side s f a) (D.side (Q := Q.flip) s f.flip b) (d Q s f a b)

def panel : Q.Panel m (p^(5*m)*p^(5*m)*(p^(c*m)*p^(c*m))) :=
  Q.toPanel (D.model s f a b d)

def finish : Finish.{u,v,w,t} p m k :=
  fun _ B s f a b => (D.panel s f a b d).solve B s

def solve (B : Track.{u,t} p m Q.G) : Q.Charged :=
  directRun (D.finish d) Q B s f

theorem correct (B : Track.{u,t} p m Q.G) (v : Q.M) :
    (D.solve s f d B v).calls ≤ (max 1 m)^2*p^(8*m) ∧
    ∀ g, Q.P.error g = v ↔ (D.solve s f d B v).reply.val.denotes g :=
  directRun_correct (D.finish d) B s f v

end Decoder

end QIso.Tensor.Problem
