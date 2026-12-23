import Quasigroup.JointStage

/-! The outer restriction and the signed program pay for distinct
transversals. Kernel lifting incurs no extra additive error term. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

namespace Stage
variable {Q} (A : Q.Stage m L) (s : Q.Input) (J : Q.KernelInput)

theorem correct (v : Q.M) :
    (∀ g, Q.P.error g = v ↔ (A.solve s J v).val.denotes g) ∧
    (A.solve s J v).val.number ≤
      Nat.log2 (Nat.card Q.G) + (2*(Signed.limit p m-1)+(L-1)) ∧
    (A.cut s J).restrict.reps.length ≤ L ∧
    (A.cut s J).restrict.generators.length ≤ 2*s.val.length*L := by
  letI := Q.projected.coefficients
  letI : DistribMulAction Q.Joint Q.projected.M := Q.projected.onM
  letI : FiniteDimensional (ZMod p) Q.projected.M := Module.Finite.of_finite
  let D := A.cut s J
  refine ⟨(A.solve s J v).property,?_,D.counts⟩
  apply D.output (A.inner.solve D.restrict.generators D.restrict.generates D.branch)
  exact fun w =>
    (A.inner.correct D.restrict.generators D.restrict.generates D.branch w).2.1

end Stage

end QIso.Tensor.Problem
