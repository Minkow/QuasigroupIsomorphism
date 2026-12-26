import Supplement.FormDual
import Supplement.ProjectiveLaw

/-!
# A matrix generator criterion for automorphisms

We use a condition on a single quotient in a specified row. It is
proved in Realization.Conclusion. Inverse transpose is expressed in
dual coordinates before passage to the prime field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup
universe v

/-- Semilinear conjugation and the extra generator in the linear row.
The semilinear changes need only induce the specified projective action. -/
def matrixGenerators {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (J : Subgroup (V ≃ₗ[K] V)) (f : Family) : Set (MulAut (Projectivization J)) :=
  {β | (∃ C : Coordinates K V K V, Induces (⁅J,J⁆ : Subgroup _).subtype C β) ∨
    (f = .linear ∧ ∃ b : Dual K V ≃ₗ[K] V,
      Induces (contragredient (⁅J,J⁆ : Subgroup _).subtype) (Coordinates.ofLinear b) β)}

/-- The generator statement for the rows used by the reduction. The
bound on dimension excludes the exceptional graph actions in low rank. -/
def MatrixAutomorphismInput (p : ℕ) : Prop :=
  ∀ (K V : Type v) [Field K] [Finite K] [CharP K p] [AddCommGroup V] [Finite V]
    [Module K V] (J : Subgroup (V ≃ₗ[K] V)) (f : Family),
    35 < finrank K V → Row K V J f → SimpleImage J →
    Subgroup.closure (matrixGenerators J f) = ⊤

theorem automorphisms_of_generators (p : ℕ) (generates : MatrixAutomorphismInput.{v} p) :
    Automorphisms.{v} p := by
  intro K V _ _ _ _ _ _ J high kind simple
  obtain ⟨f,row⟩ := kind.row
  have pe := (kind.natural (by omega)).perfect (by omega)
  have s := kind.separates (by omega)
  have all := realizes_of_generators (T := ⁅J,J⁆) (generates K V J f high row simple) (by
    intro β h
    rcases h with ⟨_,h⟩|⟨_,_,h⟩
    · exact Or.inl (h.lift pe)
    exact Or.inr (h.lift pe))
  intro β
  by_cases l : f = .linear
  · exact (all β).imp (fun h => h.lines s) (fun h => h.lines s)
  exact Or.inl ((row.no_dual_needed l (all β)).lines s)

end QIso.Supplement
