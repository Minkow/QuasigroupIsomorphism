import Quasigroup.JointNatural
import Quasigroup.JointDirect

/-! Recognition concerns only a single failed test and a possible
identification of two simple quotients. The simultaneous subgroup, its
generators, tests and cocycle solvers are built from that information. -/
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

structure Recognizer (p m k c : ℕ) [Fact p.Prime] where
  high : 20*m ≤ k
  cost : 1 ≤ c
  find : ∀ Q : Problem.{u,v,w} p, Q.Input → Q.Fits m → Q.Base k → Q.Anchor
  coordinates : ∀ (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m) (b : Q.Base k),
    (find Q s f b).Ready m k → (find Q s f b).Natural m c

namespace Recognizer
variable (D : Recognizer.{u,v,w} p m k c) {Q} (s : Q.Input)
  (f : Q.Fits m) (a : Q.Base k) (b : Q.flip.Base k)

def read : Q.SideProfile m (p^(5*m)) (p^(c*m)) :=
  let T := D.find Q s f a
  T.profile a f D.high D.cost (D.coordinates Q s f a (T.ready a f D.high))

abbrev Align :=
  ∀ (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m) (a : Q.Base k) (b : Q.flip.Base k),
    (D.read s f a).Match (D.read (Q := Q.flip) s f.flip b)

variable (same : D.Align)

def panel : Q.Panel m (p^(5*m)*p^(5*m)*(p^(c*m)*p^(c*m))) :=
  Q.combinedPanel s (D.read s f a) (D.read (Q := Q.flip) s f.flip b) (same Q s f a b)

theorem price : (D.panel s f a b same).H.index ≤ p^((10+2*c)*m) := by
  apply (D.panel s f a b same).price.trans
  rw [←pow_add,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  exact le_of_eq (by ring)

def finish : Finish.{u,v,w,t} p m k :=
  fun _ B s f a b => (D.panel s f a b same).solve B s

def solve (B : Track.{u,t} p m Q.G) : Q.Charged :=
  directRun (D.finish same) Q B s f

end Recognizer

end QIso.Tensor.Problem
