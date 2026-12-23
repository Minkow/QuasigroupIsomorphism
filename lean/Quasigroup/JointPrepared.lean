import Quasigroup.JointKernel
import Quasigroup.SignedProgram

/-! Use the bounded signed program on the actual quotient by the
translation image. This is the same input needed by the tensor recursion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

abbrev ProjectProgram (h L : ℕ) :=
  letI := Q.projected.coefficients
  letI : DistribMulAction Q.Joint Q.projected.M := Q.projected.onM
  Signed.Program.{v} p Q.Joint Q.projected.M (Q.a*Q.b) h L

variable (s : Q.Input) (J : Q.KernelInput) (D : Q.ProjectProgram h L)

def signedCut : Q.Cut s L :=
  by
    letI := Q.projected.coefficients
    letI : DistribMulAction Q.Joint Q.projected.M := Q.projected.onM
    exact ⟨J,D.H,D.price,D.test,D.law⟩

def preparedProgram (fit : Q.Fits h) : Q.Prepared s h L := by
  letI := Q.projected.coefficients
  letI : DistribMulAction Q.Joint Q.projected.M := Q.projected.onM
  letI : FiniteDimensional (ZMod p) Q.projected.M := Module.Finite.of_finite
  have dim : finrank (ZMod p) Q.projected.M ≤ h^2 :=
    Q.projected.dimension.trans (by rw [pow_two]; exact Nat.mul_le_mul fit.1 fit.2)
  let T := Q.signedCut s J D
  exact {
    cut := T
    V := D.leaf.V
    tests := Congruence.count p Q.projected.M D.leaf.V
    pins := 0
    fixed := D.leaf.fixed
    width := D.leaf.width
    size := ⟨D.leaf.tests_bound dim,Nat.zero_le _,D.leaf.size⟩
    data := D.leaf.reduce T.restrict.generators T.restrict.generates T.branch }

theorem preparedProgram_correct (fit : Q.Fits h) (v : Q.M) :
    (∀ g, Q.P.error g = v ↔ ((Q.preparedProgram s J D fit).solve v).val.denotes g) ∧
    ((Q.preparedProgram s J D fit).solve v).val.number ≤ Nat.log2 (Nat.card Q.G) + 2*(L-1) ∧
    (Q.signedCut s J D).restrict.reps.length ≤ L ∧
    (Q.signedCut s J D).restrict.generators.length ≤ 2*s.val.length*L :=
  (Q.preparedProgram s J D fit).correct v

end QIso.Tensor.Problem
