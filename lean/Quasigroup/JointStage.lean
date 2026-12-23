import Quasigroup.JointRecognized

/-! A small-index subgroup of the joint image may carry the signed
coordinates even when the full joint image has no compatible field action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

abbrev InCoordinates (H : Subgroup Q.Joint) (m : ℕ) :=
  letI := Q.xAction
  letI := Q.yAction
  Signed.Source.{v,v,v,v} p H Q.X Q.Y m

structure Stage (m L : ℕ) where
  H : Subgroup Q.Joint
  price : H.index ≤ L
  test : Q.Joint → Bool
  law : ∀ g, test g = true ↔ g ∈ H
  chart : Q.InCoordinates H m

namespace Stage
variable {Q} (A : Q.Stage m L) (s : Q.Input) (J : Q.KernelInput)

def cut : Q.Cut s L := ⟨J,A.H,A.price,A.test,A.law⟩

abbrev Inner (Q : Problem.{u,v,w} p) (H : Subgroup Q.Joint) (m : ℕ) :=
  letI := Q.projected.coefficients
  letI : DistribMulAction Q.Joint Q.projected.M := Q.projected.onM
  Signed.Program.{v} p H Q.projected.M (Q.a*Q.b) (8*m) (Signed.limit p m)

def inner : Inner Q A.H m := by
  letI := Q.xAction
  letI := Q.yAction
  letI := Q.projected.coefficients
  letI : DistribMulAction Q.Joint Q.projected.M := Q.projected.onM
  exact A.chart.program (Q.projected.R.restrict A.H) Q.projected.dimension

def solve (v : Q.M) : Q.P.Solution v := by
  letI := Q.projected.coefficients
  letI : DistribMulAction Q.Joint Q.projected.M := Q.projected.onM
  letI : FiniteDimensional (ZMod p) Q.projected.M := Module.Finite.of_finite
  let D := A.cut s J
  exact D.solve (A.inner.solve D.restrict.generators D.restrict.generates D.branch) v

end Stage

end QIso.Tensor.Problem
