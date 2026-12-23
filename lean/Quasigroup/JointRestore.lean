import Quasigroup.JointTensor

/-! Lifting the solution from the joint image uses an affine
fiber in the joint kernel. Its generators are charged to the
kernel, disjointly from the projected group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable (Q : Problem.{u,v,w} p)

structure KernelInput where
  generators : List Q.projection.ker
  generates : groupOf generators = ⊤

variable (K : Q.KernelInput)

def restore {v : Q.M} (a : Q.projected.P.Solution (Q.target v)) : Q.P.Solution v :=
  letI := Q.coefficients
  letI : FiniteDimensional (ZMod p) Q.M := Module.Finite.of_finite
  Q.quiet.finite Q.P p K.generators K.generates a

theorem restore_bound {v : Q.M} (a : Q.projected.P.Solution (Q.target v)) :
    (Q.restore K a).val.number ≤ a.val.number + Nat.log2 (Nat.card Q.projection.ker) :=
  letI := Q.coefficients
  letI : FiniteDimensional (ZMod p) Q.M := Module.Finite.of_finite
  Q.quiet.output Q.P p K.generators K.generates _ (fun _ _ => decide_eq_true_iff) a

theorem log_card :
    Nat.log2 (Nat.card Q.Joint) + Nat.log2 (Nat.card Q.projection.ker) ≤
      Nat.log2 (Nat.card Q.G) := by
  have prod : Nat.card Q.Joint * Nat.card Q.projection.ker = Nat.card Q.G := by
    rw [MonoidHom.ker_rangeRestrict,← Subgroup.index_ker Q.both,Subgroup.index_mul_card]
  apply (Nat.le_log2 Nat.card_pos.ne').mpr
  rw [pow_add,←prod]
  exact Nat.mul_le_mul ((Nat.le_log2 Nat.card_pos.ne').mp le_rfl)
    ((Nat.le_log2 Nat.card_pos.ne').mp le_rfl)

theorem restore_size {v : Q.M} (a : Q.projected.P.Solution (Q.target v)) {b : ℕ}
    (cap : a.val.number ≤ Nat.log2 (Nat.card Q.Joint) + b) :
    (Q.restore K a).val.number ≤ Nat.log2 (Nat.card Q.G) + b := by
  have r := Q.restore_bound K a
  have h := Q.log_card
  omega

end Problem
end QIso.Tensor
