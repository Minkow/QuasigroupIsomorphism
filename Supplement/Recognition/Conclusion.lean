import Supplement.Recognition.Present

/-!
# Identification in the common defining characteristic

The quotient is used as an abstract group. No order table, simplicity
assumption or description of automorphisms is needed for identification.
The final corollary has exactly the type used by the coordinate comparison.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {G : Type u} [Group G] [Finite G]
  {L W : Type w} [Field L] [AddCommGroup W] [Module L W]
  [Finite K] [Finite V] [Finite L] [Finite W]
  (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
  (hi : 17 ≤ finrank K V) (hj : 17 ≤ finrank L W)
include p hi hj

theorem polar_equivalence {O : Model K V} {D : Model L W}
    (C : Cover (Derived O) G) (E : Cover (Derived D) G) :
    ∃ f : PolarPoint O ≃ PolarPoint D, Matches (polarAction C) (polarAction E) f ∧
      Collineation f := by
  letI := has_points hi O
  letI := has_points hj D
  obtain ⟨f,h⟩ := (polar_least hi C p).compare (polar_least hj E p) (polar_sharp hj E p)
  exact ⟨f,h,collinear hi hj h⟩

theorem common_quotient {J : Subgroup (V ≃ₗ[K] V)} {A : Subgroup (W ≃ₗ[L] W)}
    {s t : Family} (r : Row K V J s) (q : Row L W A t)
    (C : Cover ⁅J,J⁆ G) (E : Cover ⁅A,A⁆ G) :
    s = t ∧ Nat.card K = Nat.card L ∧ finrank K V = finrank L W := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : FiniteDimensional L W := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  letI : Nontrivial W := finrank_pos_iff.mp (show 0 < finrank L W by omega)
  rcases present r with ⟨rfl,rfl⟩|⟨O,rfl,rfl⟩ <;>
    rcases present q with ⟨rfl,rfl⟩|⟨D,rfl,rfl⟩
  · have i : 2 < finrank K V := by omega
    have j : 2 < finrank L W := by omega
    letI := ordinary_nonempty i
    letI := ordinary_nonempty j
    have a := ordinary_least C p i
    have b := ordinary_least E p j
    exact ⟨rfl,ordinary_parameters p i j (Nat.le_antisymm (a.order b) (b.order a))⟩
  · exact (ordinary_ne_polar hi hj p C E).elim
  · exact (ordinary_ne_polar hj hi p E C).elim
  obtain ⟨_,_,h⟩ := polar_equivalence p hi hj C E
  exact ⟨h.family_eq hi hj,h.field hi hj,h.dim hi hj⟩

omit [Finite G] in
theorem identify {J : Subgroup (V ≃ₗ[K] V)} {A : Subgroup (W ≃ₗ[L] W)}
    {s t : Family} (r : Row K V J s) (q : Row L W A t)
    (α : Projectivization J ≃* Projectivization A) :
    s = t ∧ Nat.card K = Nat.card L ∧ finrank K V = finrank L W := by
  letI := Implementer.finiteLinear L W
  exact common_quotient p hi hj r q (centralCover (separates hi r) α)
    (centralCover (separates hj q) (MulEquiv.refl _))

end QIso.Supplement.Recognition

namespace QIso.Supplement
universe v w

theorem recognize_rows (p : ℕ) [Fact p.Prime] : RowIdentification.{v,w} p := by
  intro K V _ _ _ _ _ _ J f L W _ _ _ _ _ _ A g hi hj r s _ _ e
  exact Recognition.identify p (by omega) (by omega) r s e.some

end QIso.Supplement
