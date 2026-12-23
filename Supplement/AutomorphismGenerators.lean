import Supplement.FormDual
import Supplement.ProjectiveLaw

/-!
# The remaining external input for automorphisms

This is the matrix generator consequence of the classical automorphism
theorem. The input concerns one nonabelian simple quotient, in a
specified row, and contains no equivalence of additive or prime-field
representations. Inverse transpose is expressed in dual coordinates.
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

/-- An external classification input. The bound on dimension excludes
both the exceptional symplectic graph action and triality. -/
def MatrixAutomorphismInput (p : ℕ) : Prop :=
  ∀ (K V : Type v) [Field K] [Finite K] [CharP K p] [AddCommGroup V] [Finite V]
    [Module K V] (J : Subgroup (V ≃ₗ[K] V)) (f : Family),
    35 < finrank K V → Row K V J f → SimpleImage J →
    Subgroup.closure (matrixGenerators J f) = ⊤

theorem automorphisms_of_generators (p : ℕ) (external : MatrixAutomorphismInput.{v} p) :
    Automorphisms.{v} p := by
  intro K V _ _ _ _ _ _ J high kind simple
  obtain ⟨f,row⟩ := kind.row
  have pe := (kind.natural high).perfect high
  have s := kind.separates high
  have all := realizes_of_generators (T := ⁅J,J⁆) (external K V J f high row simple) (by
    intro β h
    rcases h with ⟨_,h⟩|⟨_,_,h⟩
    · exact Or.inl (h.lift pe)
    exact Or.inr (h.lift pe))
  intro β
  by_cases l : f = .linear
  · exact (all β).imp (fun h => h.lines s) (fun h => h.lines s)
  exact Or.inl ((row.no_dual_needed l (all β)).lines s)

end QIso.Supplement
