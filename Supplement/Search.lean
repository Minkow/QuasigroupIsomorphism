import Quasigroup.RebuiltConclusion
import Supplement.SmallIndexProof
import Supplement.RowIdentification
import Supplement.AutomorphismGenerators

/-!
# From finite group inputs to the frozen search specification

The hypotheses are explicit parameters. In particular, a proof of the
two representation laws from this list does not prove the classification
inputs themselves. The conclusion is exactly the operation count and
correctness assertion of the original search.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
universe v

structure Inputs : Prop where
  permutation : Factors.PrimitiveSize.{v}
  pair : Factors.PairGeneration.{v}
  schreier : Factors.Schreier.{v}
  outerIndex : OuterIndexInput.{v}
  smallBase : ∀ p : ℕ, [Fact p.Prime] → SmallBaseInput.{v} p
  rows : ∀ p : ℕ, [Fact p.Prime] → RowIdentification.{v,v} p
  automorphisms : ∀ p : ℕ, [Fact p.Prime] → MatrixAutomorphismInput.{v} p

namespace Inputs

theorem representations (h : Inputs.{v}) : Tensor.Problem.ClassicalFacts.{v,v,v} 40 where
  primitive p _ := primitive_of_classification p h.pair h.outerIndex (h.smallBase p)
  graphs p _ := projective_of_rows p (h.rows p)
    (automorphisms_of_generators p (h.automorphisms p))

theorem laws (h : Inputs.{v}) : KnownBoard.Laws.{v} 40 :=
  ⟨h.representations,h.permutation,h.pair,h.schreier⟩

theorem concrete (h : Inputs.{0}) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ w : FibreScale.Ready n 40 Rebuilt.saving,
      ∀ P Q : Table (Fin n), Rebuilt.Specification h.laws w P Q :=
  Rebuilt.concrete h.laws

end Inputs
end QIso.Supplement
