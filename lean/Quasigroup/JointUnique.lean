import Quasigroup.JointAnchor
import Quasigroup.TwinForcing

/-! In a large failed slot, any two proposed normal quasisimple subgroups of the specified index coincide. This argument does not assume a soluble quotient. -/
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

namespace Anchor
variable {Q} (A B : Q.Anchor) (b : Q.Base k) (f : Q.Fits m) (high : 20*m ≤ k)

include b f high

theorem inside : A.R ≤ B.R := by
  letI := A.normal
  letI := B.normal
  have bound : (A.R ⊓ B.R).index < (center A.R).index :=
    Subgroup.index_inf_le.trans_lt
      ((Nat.mul_le_mul (A.price f) (B.price f)).trans_lt (A.huge b f high))
  have e := Twins.large_image (MonoidHom.id Q.Marginal) Function.surjective_id
    A.quasi (inferInstance : (A.R ⊓ B.R).Normal) (fun _ h => h.1) bound
  rw [Subgroup.map_id] at e
  exact inf_eq_left.mp e

theorem unique : A = B := by
  have h := le_antisymm (A.inside B b f high) (B.inside A b f high)
  cases A
  cases B
  simp only at h
  cases h
  rfl

end Anchor

end QIso.Tensor.Problem
