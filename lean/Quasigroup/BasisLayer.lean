import Quasigroup.OddObstruction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod

/-! The two additive generating sets in a norm step can both be
taken from actual prime-field bases. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Glue
universe u v
variable {R : Type u} [Ring R] [StarRing R] {B : Type v} [Ring B] [StarRing B]

namespace Step
variable [Finite R] {p : ℕ} [Fact p.Prime]

section
variable [Module (ZMod p) R] (S : Submodule (ZMod p) R)

def vectors : Set R :=
  letI : Module.Finite (ZMod p) S := Module.Finite.of_finite
  S.subtype '' Set.range (Module.finBasis (ZMod p) S)

omit [StarRing R] in
theorem vectors_span : Submodule.span (ZMod p) (vectors S) = S := by
  unfold vectors
  rw [Submodule.span_image,Module.Basis.span_eq,Submodule.map_top,Submodule.range_subtype]

omit [StarRing R] in
theorem vectors_count : (vectors S).ncard = Module.finrank (ZMod p) S := by
  letI : Module.Finite (ZMod p) S := Module.Finite.of_finite
  unfold vectors
  rw [Set.ncard_image_of_injective _ S.injective_subtype,
    Set.ncard_range_of_injective (Module.finBasis (ZMod p) S).injective,Nat.card_fin]

end

def prepare (D : Step R B) (char : ∀ x : R, p • x = 0)
    (affine : p = 2 → D.Affine) : D.Routine := by
  letI := AddCommGroup.zmodModule char
  refine ⟨p,inferInstance,vectors (D.full.toZModSubmodule p),
    vectors (D.layer.skew.toZModSubmodule p),vectors_span _,vectors_span _,?_⟩
  by_cases h : p = 2
  · exact affine h
  exact D.oddSolve (Nat.odd_iff.mpr ((Fact.out : p.Prime).eq_two_or_odd.resolve_left h)) char

end Step
end QIso.Congruence
