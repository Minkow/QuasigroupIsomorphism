import Supplement.Index.LinearDegree
import Supplement.Index.PolarDegree
import Supplement.Index.MatrixOrder
import Supplement.Index.LogBounds
import Supplement.Residual

/-!
# The almost simple estimate in all high-dimensional classical rows

Any faithful permutation action of the projective quotient suffices,
whether or not the action extends to its full automorphism group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Module Subgroup Isometry Sesqui Outer
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
open Primitive Factors
variable [Finite K] [Finite V] {J : Subgroup (V ≃ₗ[K] V)}
  {X : Type u} [Finite X]

theorem model_bound (r : Classical K V J) (hi : 35 < finrank K V)
    (ρ : Projectivization J →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ bits (MulAut (Projectivization J)) ≤ budget (Nat.card X) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  letI := Implementer.finiteLinear K V
  have q : 2 ≤ Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rcases r.presentation with h|⟨O,h⟩
  · subst J
    obtain ⟨d,e⟩ := Linear.degree hi ρ k
    refine ⟨degree_large (by omega : 5 ≤ finrank K V - 3) q d,?_⟩
    have c := linear_order r hi
    rcases q.eq_or_lt with t|t
    · rw [←t] at c
      exact binary_log hi (e t.symm) c Nat.card_pos
    · exact linear_log hi t d c Nat.card_pos
  subst J
  have d := Isometric.degree hi ρ k
  exact ⟨degree_large (by omega : 5 ≤ finrank K V - 8) q d,
    polar_log hi q d (polar_order O hi r) Nat.card_pos⟩

end QIso.Supplement.Index

namespace QIso.Supplement
open Primitive Factors
universe u

theorem LargeClassical.order {T X : Type u} [Group T] [Finite X] (h : LargeClassical T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ bits (MulAut T) ≤ budget (Nat.card X) := by
  obtain ⟨K,V,_,_,_,_,_,J,r,m,⟨e⟩⟩ := h
  have b := Index.model_bound r m (ρ.comp e.symm.toMonoidHom) (k.comp e.symm.injective)
  unfold bits
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  exact b

end QIso.Supplement
