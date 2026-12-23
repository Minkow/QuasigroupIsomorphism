import Quasigroup.JointTrim
import Quasigroup.JointSignedSystem

/-! Restriction to a subgroup retains the input slots and the
subquotient relation. Its generator list is computed separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

def restrictedTo (H : Subgroup Q.G) : Problem.{u,v,w} p where
  G := H
  X := Q.X
  Y := Q.Y
  M := Q.M
  R := Q.R.restrict H
  P := Q.P.on H

theorem restricted_fits (H : Subgroup Q.G) (f : Q.Fits m) : (Q.restrictedTo H).Fits m := f

theorem projected_fits (f : Q.Fits m) : Q.projected.Fits m := f

abbrev within (H : Subgroup Q.Joint) := Q.projected.restrictedTo H

end QIso.Tensor.Problem
