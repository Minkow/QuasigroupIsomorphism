import Quasigroup.RebuiltConclusion
import Supplement.SmallIndexProof
import Supplement.Realization.Conclusion

/-!
# From finite group inputs to the frozen search specification

The projective law is proved without external parameters. The primitive
law uses the small-base alternatives and two-generation. The search also
uses the primitive permutation bound and the Schreier hypothesis.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
universe v

structure Inputs : Prop where
  permutation : Factors.PrimitiveSize.{v}
  pair : Factors.PairGeneration.{v}
  schreier : Factors.Schreier.{v}
  smallBase : ∀ p : ℕ, [Fact p.Prime] → SmallBaseInput.{v} p

namespace Inputs

theorem representations (h : Inputs.{v}) : Tensor.Problem.ClassicalFacts.{v,v,v} 40 where
  primitive p _ := primitive_of_classification p h.pair (h.smallBase p)
  graphs p _ := projective_law p

theorem laws (h : Inputs.{v}) : KnownBoard.Laws.{v} 40 :=
  ⟨h.representations,h.permutation,h.pair,h.schreier⟩

theorem concrete (h : Inputs.{0}) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ w : FibreScale.Ready n 40 Rebuilt.saving,
      ∀ P Q : Table (Fin n), Rebuilt.Specification h.laws w P Q :=
  Rebuilt.concrete h.laws

end Inputs
end QIso.Supplement
