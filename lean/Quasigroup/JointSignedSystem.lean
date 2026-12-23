import Quasigroup.SignedSource
import Quasigroup.TensorProjection

/-! Attach the signed calculation to an arbitrary tensor problem on
its present group, without taking another joint image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

abbrev Chart (m : ℕ) := Signed.Source.{u,v,v,v} p Q.G Q.X Q.Y m

def compileChart (C : Q.Chart m) :
    letI := Q.coefficients
    Signed.Program.{v} p Q.G Q.M (Q.a*Q.b) (8*m) (Signed.limit p m) := by
  letI := Q.coefficients
  exact C.program Q.R Q.dimension

def applyChart (C : Q.Chart m) (s : Q.Input) (v : Q.M) : Q.P.Solution v := by
  letI := Q.coefficients
  letI : FiniteDimensional (ZMod p) Q.M := Module.Finite.of_finite
  exact (Q.compileChart C).solve s.val s.property Q.P v

theorem chart_bounds (C : Q.Chart m) (s : Q.Input) (v : Q.M) :
    letI := Q.coefficients
    (Q.applyChart C s v).val.number ≤
      Nat.log2 (Nat.card Q.G) + 2*(Signed.limit p m-1) ∧
    ((Q.compileChart C).restrict s.val s.property).reps.length ≤ Signed.limit p m ∧
    ((Q.compileChart C).restrict s.val s.property).generators.length ≤
      2*s.val.length*Signed.limit p m := by
  letI := Q.coefficients
  letI : FiniteDimensional (ZMod p) Q.M := Module.Finite.of_finite
  exact ((Q.compileChart C).correct s.val s.property Q.P v).2

end QIso.Tensor.Problem
