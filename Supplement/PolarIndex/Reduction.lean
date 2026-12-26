import Supplement.PolarIndex.Automorphisms
import Supplement.Threshold.Tests
import Supplement.Residual

/-!
# Classical quotients below the natural-module threshold

The comparison with the least index uses two-generation only
where the automorphism group has not already been bounded directly.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Overlap
variable {T : Type v} [Group T] [Finite T] [IsSimpleGroup T]

theorem ClassicalFrom.reduce (c : ClassicalFrom 7 T) (two : Factors.PairGeneration.{v})
    (na : Diagonal.Nonabelian T) : SLImage T ∨ LargeClassical T ∨ Threshold.Test T := by
  obtain ⟨K,V,_,_,_,_,_,J,r,h,⟨e⟩⟩ := c
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  by_cases high : 35 < finrank K V
  · exact Or.inr (Or.inl ⟨K,V,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,J,r,high,⟨e⟩⟩)
  rcases r.presentation with a|⟨O,a⟩
  · subst J
    have i := LinearImage.model (by omega : 5 ≤ finrank K V)
    exact Or.inl (i.image e.symm.toMonoidHom e.symm.surjective).unrestricted
  subst J
  right; right
  have l : leastIndex T ≤ Threshold.height (1 : T) := le_trans (le_max_left _ _) (le_max_right _ _)
  by_cases d : 17 ≤ finrank K V
  · exact ⟨1,(PolarIndex.direct d (by omega) e).trans (Nat.pow_le_pow_left l _)⟩
  apply Threshold.Square.test _ two na
  exact ⟨1,(PolarIndex.medium h (by omega) e).trans (Nat.pow_le_pow_left l _)⟩

end QIso.Supplement
