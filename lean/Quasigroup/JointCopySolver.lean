import Quasigroup.JointCopyTypes

/-! Only a proposition on the original modules is needed to invoke the computed two-slot correspondence. Neither case distinctions nor explicit matches occur in that input. -/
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

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

namespace FormDecoder
variable (D : FormDecoder.{u,v,w} p m k c) {Q} (s : Q.Input) (f : Q.Fits m) (a : Q.Base k)
  (b : Q.flip.Base k)

theorem usingDual (A : Q.Anchor) (r : A.Ready m k) (U : Generators A.R)
    (n : U.list.length ≤ Q.rounds) (h : LinearType A.R) :
    (D.decoder.read Q f a A r U n).alsoDual := by
  simp only [decoder]
  split
  · exact A.probeDual a f D.high r U _
  rename_i v
  exact (v ((A.probe (c := c) a f D.high r U).correct.mpr h)).elim

theorem sideDual (h : LinearType (D.decoder.side s f a).R) : (D.decoder.side s f a).HasDual :=
  let d := D.decoder.theory Q f a
  D.usingDual f a (d.anchor s a f D.high) ((d.anchor s a f D.high).ready a f D.high)
    (d.generators s a f D.high) (d.length s a f D.high) h

def MatchLaw (p m k : ℕ) [Fact p.Prime] :=
  ∀ (Q : Problem.{u,v,w} p), Q.Fits m → Q.Base k → Q.flip.Base k → Q.Matched

variable (law : MatchLaw.{u,v,w} p m k)
include law in
theorem valid : D.decoder.Compatible :=
  fun W s f a b => (law W f a b).compatible _ _ (D.decoder.recovered s f a)
    (D.decoder.recovered (Q := W.flip) s f.flip b) (D.sideDual s f a)

def links : D.decoder.Transport := D.decoder.computed (D.valid law)

def answer (B : Track.{u,t} p m Q.G) : Q.Charged := D.decoder.solve s f (D.links law) B

theorem answer_ok (B : Track.{u,t} p m Q.G) (v : Q.M) :
    (D.answer s f law B v).calls ≤ (max 1 m)^2*p^(8*m) ∧
    ∀ g, Q.P.error g = v ↔ (D.answer s f law B v).reply.val.denotes g :=
  D.decoder.via_test s f (D.valid law) B v

end FormDecoder

end QIso.Tensor.Problem
