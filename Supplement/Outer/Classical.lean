import Supplement.Outer.Field
import Supplement.Outer.Refinement
import Supplement.Realization.Conclusion

/-!
# Outer automorphisms of the high-dimensional classical rows

The third derived subgroup is trivial, without requiring simplicity of
the projective quotient. In the linear row the graph action costs one
step. In the polar rows duality is already realized by the form, and
that step is available to remove the multiplier.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Outer
open Module Subgroup Polar
universe v
variable {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
  {J : Subgroup (V ≃ₗ[K] V)} (r : Classical K V J) (hi : 17 ≤ finrank K V)
include r hi

theorem realizations (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ a, Realizes (⁅J,J⁆ : Subgroup _).subtype a := by
  obtain ⟨s,t⟩ := r.row
  have pe := (r.natural hi).perfect hi
  apply realizes_of_generators (Realization.generators p hi t)
  intro a m
  rcases m with ⟨_,h⟩|⟨_,_,h⟩
  · exact Or.inl (h.lift pe)
  exact Or.inr (h.lift pe)

theorem classical_series :
    derivedSeries (Factors.Out (Projectivization J)) 3 = ⊥ := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  letI : Finite (V ≃ₗ[K] V) := Trim.finite_aut
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  have all := realizations r hi p
  rcases r.presentation with e|⟨O,e⟩
  · subst J
    exact below_inner 2 (linear_series p all) le_rfl
  subst J
  let T := Recognition.Derived O
  have direct : ∀ a ∈ derivedSeries (MulAut (Projectivization (fullGroup O))) 0,
      Direct T.subtype a := by
    intro a _
    rcases all a with m|m
    · exact m
    have u := m.comp (dual_by_form O.B ((Recognition.inside O).trans inf_le_left))
    rwa [mul_one] at u
  have linear := step (n := 0) (by_closed T ⊤) direct (fun _ _ => linear_commutator p)
  have isometry := step (n := 1) (by_closed T (fullGroup O)) linear (fun _ _ => polar_step O hi)
  exact below_inner 2 isometry le_rfl

theorem classical_solvable : IsSolvable (Factors.Out (Projectivization J)) :=
  ⟨3,classical_series r hi⟩

end QIso.Supplement.Outer
