import Quasigroup.JointClassicalLaw

/-! A tensor solver requiring two propositions about the original representations. All subgroup, scalar, coordinate and transport data are recovered by the program. -/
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

open Frames

namespace ClassicalLaw

variable (law : ClassicalLaw.{u,v,w} p m k) (high : 40*m ≤ k)
  (pairs : FormDecoder.MatchLaw.{u,v,w} p m k) {Q} (s : Q.Input) (f : Q.Fits m)
  (B : Track.{u,t} p m Q.G)

def solve : Q.Charged := (law.decoder high).answer s f pairs B

theorem correct (v : Q.M) : (law.solve high pairs s f B v).calls ≤ (max 1 m)^2*p^(8*m) ∧
    ∀ g, Q.P.error g = v ↔ (law.solve high pairs s f B v).reply.val.denotes g :=
  (law.decoder high).answer_ok s f pairs B v

theorem local_tests :
    FormDecoder.MatchLaw.{u,v,w} p m k ↔
      ∀ (W : Problem.{u,v,w} p) (l : W.Input) (d : W.Fits m) (a : W.Base k),
        W.flip.Base k → (law.decoder high).observe l d a = true :=
  (law.decoder high).law_iff

end ClassicalLaw

end QIso.Tensor.Problem
