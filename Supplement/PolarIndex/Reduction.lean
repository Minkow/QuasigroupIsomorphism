import Supplement.PolarIndex.Automorphisms
import Supplement.Threshold.Tests
import Supplement.Residual
import Supplement.LowPolar.Ends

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

omit [Finite T] in
theorem SLImage.classical (c : SLImage T) (na : Diagonal.Nonabelian T) :
    ClassicalFrom 0 T := by
  obtain ⟨K,_,_,n,_,⟨e⟩⟩ := c.projective na
  exact ⟨K,Fin n → K,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,⊤,.linear,Nat.zero_le _,⟨e⟩⟩

theorem ClassicalFrom.reduce (c : ClassicalFrom 0 T) (two : Factors.PairGeneration.{v})
    (na : Diagonal.Nonabelian T) : SLImage T ∨ LargeClassical T ∨ Threshold.Test T := by
  obtain ⟨K,V,_,_,_,_,_,J,r,_,⟨e⟩⟩ := c
  by_cases z : finrank K V ≤ 6
  · exact (LowPolar.low e r z na).imp id (fun w => Or.inr (w.test two na))
  have h : 7 ≤ finrank K V := by omega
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
  by_cases d : 11 ≤ finrank K V
  · exact ⟨1,(PolarIndex.direct d (by omega) e).trans (Nat.pow_le_pow_left l _)⟩
  apply Threshold.Square.test _ two na
  exact ⟨1,(PolarIndex.medium h (by omega) e).trans (Nat.pow_le_pow_left l _)⟩

end QIso.Supplement
