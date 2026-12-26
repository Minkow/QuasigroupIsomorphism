import Supplement.ScalarDescent
import Supplement.ClassicalPresentation
import Supplement.PermutationModel
import Supplement.OddLift
import Supplement.ScalarExtension

/-!
# Models and the broader small-base alternative

The active input is defined in Supplement.Nonalternating. The broader
version is retained for its implication to that input. The permutation
kernel, perfection of the natural image and additive descent are proved
separately.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Separation Moving Clifford
universe v

variable {G D V : Type v} [Group G] [Field D] [AddCommGroup V] [Module D V]

/-- We also allow the original odd-dimensional orthogonal model in
characteristic two at the point of classification. Its fixed radical
excludes this alternative after descent. -/
def MatrixModel {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
    (J : Subgroup (W ≃ₗ[K] W)) : Prop :=
  Classical K W J ∨ ∃ O : OddForm K W, J = quadraticGroup K O.q

/-- All comparison maps in this predicate live over the common extension.
There is no additive embedding of the natural space into the given module
among the inputs. -/
def ExtendedNatural (p : ℕ) (D : Type v) [Field D] [Module D V] (ρ : G →* AddAut V)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) : Prop :=
  ∃ (K W : Type v) (_ : Field K) (_ : Finite K) (_ : CharP K p)
      (_ : AddCommGroup W) (_ : Finite W) (_ : Module K W) (T : Subgroup (W ≃ₗ[K] W)),
    (∃ J : Subgroup (W ≃ₗ[K] W), MatrixModel J ∧ T = ⁅J,J⁆) ∧
    ∃ (C Z : Type v) (_ : Field C) (_ : Algebra D C) (_ : Algebra K C)
      (_ : AddCommGroup Z) (_ : Module C Z)
      (A : ScalarChart D V C Z) (B : ScalarChart K W C Z),
      ProjectivelyEqual (A.extended ρ lin).range
        (B.extended (additive T.subtype) (fun g c x => map_smul g.val c x)).range

/-- A section of the permutation module with no prescribed kernel. -/
def PermutationConstituent (D : Type v) [Field D] [Module D V] (ρ : G →* AddAut V) : Prop :=
  ∃ (I : Type v) (_ : Fintype I) (σ : G →* Equiv.Perm I)
    (U : Submodule D (I → D)) (π : U →ₗ[D] V), Deletion.Section ρ σ U π

/-- The earlier classification hypothesis, restricted to
the faithful quasisimple case and matrix dimension greater than 35. -/
def SmallBaseInput (p : ℕ) : Prop :=
  ∀ (G D V : Type v) [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] (ρ : G →* AddAut V),
    Quasi G → Function.Injective ρ → ∀ lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x,
    AbsolutelyIrreducible.{v,v,v} D ρ → 35 < finrank D V →
    (∃ k ≤ 6, HasBase ρ k) ∨ PermutationConstituent D ρ ∨ ExtendedNatural p D ρ lin

theorem ExtendedNatural.descend {p : ℕ} [Fact p.Prime] {ρ : G →* AddAut V}
    {lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x}
    (h : ExtendedNatural p D ρ lin) (q : Quasi G) (d : Dense ρ D) (dim : 35 < finrank D V) :
    ∃ (K W : Type v) (_ : Field K) (_ : Finite K) (_ : CharP K p)
      (_ : AddCommGroup W) (_ : Nontrivial W) (_ : Module K W)
      (T : Subgroup (W ≃ₗ[K] W)) (φ : G →* T) (e : W ≃+ V),
      Natural T ∧ finrank K W = finrank D V ∧ Function.Surjective φ ∧
      ∀ g x, e ((φ g).val x) = ρ g (e x) := by
  obtain ⟨K,W,_,_,_,_,_,_,T,⟨J,kind,same⟩,C,Z,_,_,_,_,_,A,B,e⟩ := h
  let α := A.extended ρ lin
  let β := B.extended (additive T.subtype) (fun g c x => map_smul g.val c x)
  have a : A.Extends ρ α := A.element_incl _ _
  have b : B.Extends (additive T.subtype) β := B.element_incl _ _
  have big : 35 < finrank K W := by rw [B.dimension,←A.dimension]; exact dim
  letI : FiniteDimensional K W := Module.Finite.of_finite
  letI : Nontrivial W := finrank_pos_iff.mp (show 0 < finrank K W by omega)
  have nat : Natural T := by
    rcases kind with kind|⟨O,odd⟩
    · rw [same]
      exact kind.natural (by omega)
    have sub : α.range ≤ β.range :=
      (perfect_range α q.perfect).symm.le.trans
        ((derived_inclusion e).trans (commutator_le_self _))
    have t : T ≤ quadraticGroup K O.q := by rw [same,odd]; exact commutator_le_self _
    exact (O.reducible (by omega) t (extension_irreducible a b d sub)).elim
  obtain ⟨φ,u,onto,hit⟩ := scalar_descent a b d lin (nat.unit p (by omega)) q.perfect (nat.perfect (by omega)) e
  exact ⟨K,W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,T,φ,u,nat,B.dimension.trans A.dimension.symm,onto,hit⟩

end QIso.Supplement
