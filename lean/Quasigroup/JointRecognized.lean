import Quasigroup.JointPrepared
import Quasigroup.SignedSource

/-! Recognize the two slots once. Translation removal for the
cocycle cannot invalidate the slot witnesses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

abbrev Recognized (m : ℕ) :=
  letI := Q.xAction
  letI := Q.yAction
  Signed.Source.{v,v,v,v} p Q.Joint Q.X Q.Y m

def recognizedProgram (D : Q.Recognized m) : Q.ProjectProgram (8*m) (Signed.limit p m) := by
  letI := Q.xAction
  letI := Q.yAction
  letI := Q.projected.coefficients
  letI : DistribMulAction Q.Joint Q.projected.M := Q.projected.onM
  exact D.program Q.projected.R Q.projected.dimension

def recognizedPrepare (s : Q.Input) (J : Q.KernelInput) (f : Q.Fits m)
    (D : Q.Recognized m) : Q.Prepared s (8*m) (Signed.limit p m) :=
  Q.preparedProgram s J (Q.recognizedProgram D)
    ⟨f.1.trans (by omega),f.2.trans (by omega)⟩

end QIso.Tensor.Problem
