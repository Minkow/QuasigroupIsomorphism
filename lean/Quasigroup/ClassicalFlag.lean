import Quasigroup.JointClassification
import Quasigroup.TrackedFlag

/-! The mixed recursion on a tensor flag now uses only a target base and the two representation-theoretic propositions. Its counter is separate from the tensor counters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor Module
attribute [local instance] Tensor.diagonal
universe u v w r t
variable {C : Type w} [Group C] {M : Type v} [AddCommGroup M]
  [DistribMulAction C M] {p m c n : ℕ} [Fact p.Prime]
  (a : Problem.ClassicalFacts.{w,v,v} c)
  (T : Problem.Track.{w,t} p m C)

namespace TensorFlag
variable (L : TensorFlag p m C M n)


def classifiedMatrix (killed : ∀ x : M, p • x = 0) : MatrixSolver.{u,v,w} C M :=
  L.trackedMatrix (a.decoder p m).decoder ((a.decoder p m).links a.two) T killed

variable {D : Type r} [Group D] [Finite D] [IsSolvable D] [Finite M]
    [DistribMulAction D M] {N : ℕ} (h : Actions C D M p N)

def classified : Program.{u,v,w,r} C D M N :=
  L.tracked (a.decoder p m).decoder ((a.decoder p m).links a.two) T h

variable {G : Type u} [Group G] [Finite G] [DistribMulAction G M]
    (x : Input G) (f : Maps G C D M) (P : Patch G M) (y : M)

theorem classified_correct :
    let out := L.classified a T h G x f P y
    out.calls ≤ (width M)^11 * (1+((width M+1)*(width M+1))^10*N) ∧
      ∀ g, P.error g = y ↔ out.reply.val.denotes g :=
  L.tracked_correct (a.decoder p m).decoder ((a.decoder p m).links a.two) T h x f P y

end TensorFlag
end QIso.Mixed

