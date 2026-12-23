import Quasigroup.JointNatural

/-! Derive generators of the active subgroup by a bounded coset traversal from a membership test. This also covers a subgroup fixing extra coordinates pointwise. -/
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

namespace Anchor
variable {Q} (A : Q.Anchor)

structure Active (m c : ℕ) where
  U : Subgroup A.R
  bound : U.index ≤ p^(c*m)
  test : A.R → Bool
  correct : ∀ g, test g = true ↔ g ∈ U
  data : Twins.Axis.{v,v} p U m
  slot : Twins.Slot data (Q.Marginal.subtype.comp (A.R.subtype.comp U.subtype))

namespace Active
variable {A} (D : A.Active m c) (S : Twins.Generators A.R)

def restriction : Patch.Restriction D.U S.list (p^(c*m)) :=
  Patch.buildRestriction _ D.test _ _ D.correct S.generate
    (Glue.Reply.relative (by rw [Subgroup.relIndex_top_right]; exact D.bound) le_top)

def natural : A.Natural m c where
  U := D.U
  bound := D.bound
  gens := ⟨(D.restriction S).generators,(D.restriction S).generates⟩
  data := D.data
  slot := D.slot

theorem count :
    (D.restriction S).reps.length ≤ p^(c*m) ∧
    (D.natural S).gens.list.length ≤ 2*S.list.length*p^(c*m) :=
  ⟨(D.restriction S).number,(D.restriction S).size⟩
end Active
end Anchor

end QIso.Tensor.Problem
