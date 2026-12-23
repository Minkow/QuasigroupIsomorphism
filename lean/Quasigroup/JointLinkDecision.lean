import Quasigroup.JointLinkScreen
import Quasigroup.JointFormDecoder

/-! The remaining compatibility condition is a proposition. The transports used by the tensor recursion are computed from its input and the individual coordinate algorithms. -/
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

namespace Decoder
variable (D : Decoder.{u,v,w} p m k c) {Q} (s : Q.Input) (f : Q.Fits m) (a : Q.Base k)
  (b : Q.flip.Base k)

theorem recovered : (D.side s f a).recoveredN :=
  (Q.thirds_eq s).symm

def check : Q.LinkScreen (D.side s f a) (D.side (Q := Q.flip) s f.flip b) :=
  Q.screen s _ _ (D.recovered s f a) (D.recovered (Q := Q.flip) s f.flip b)

def Compatible : Prop :=
  ∀ (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m) (a : Q.Base k)
    (b : Q.flip.Base k), Nonempty (Q.Link (D.side s f a) (D.side (Q := Q.flip) s f.flip b))

theorem compatible_iff : D.Compatible ↔ ∀ (Q : Problem.{u,v,w} p) (s : Q.Input)
    (f : Q.Fits m) (a : Q.Base k) (b : Q.flip.Base k), (D.check s f a b).test = true :=
  ⟨fun h _ s f a b => (D.check s f a b).correct.mpr (h _ s f a b),
    fun h _ s f a b => (D.check s f a b).correct.mp (h _ s f a b)⟩

def computed (c : D.Compatible) : D.Transport :=
  fun _ s f a b => (D.check s f a b).result (D.compatible_iff.mp c _ s f a b)

theorem via_test (h : D.Compatible) (B : Track.{u,t} p m Q.G) (v : Q.M) :
    (D.solve s f (D.computed h) B v).calls ≤ (max 1 m)^2*p^(8*m) ∧
    ∀ g, Q.P.error g = v ↔ (D.solve s f (D.computed h) B v).reply.val.denotes g :=
  D.correct s f (D.computed h) B v

end Decoder

end QIso.Tensor.Problem
