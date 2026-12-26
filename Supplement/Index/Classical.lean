import Supplement.Index.LinearDegree
import Supplement.FullDegree.Conclusion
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

theorem ordinary_bound (hi : 4 < finrank K V)
    (ρ : Realization.LinearQuotient K V →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ bits (Realization.LinearAut K V) ≤ budget (Nat.card X) := by
  letI := Implementer.finiteLinear K V
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨d,e⟩ := Linear.projective_degree hi ρ k
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  have c := linear_order _ (ordinary_realizations p (by omega : 2 < finrank K V))
  have q : 2 ≤ Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rcases q.eq_or_lt with t|t
  · rw [←t] at c
    have b := e t.symm
    have lo : 16 ≤ 2^(finrank K V-1) :=
      (show 16 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨by omega,binary_log hi b c Nat.card_pos⟩
  have lo : 25 ≤ 3^(finrank K V-1) :=
    (show 25 ≤ 3^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨lo.trans ((Nat.pow_le_pow_left t _).trans d),linear_log hi t d c Nat.card_pos⟩

theorem model_bound (r : Classical K V J) (hi : 9 ≤ finrank K V)
    (ρ : Projectivization J →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ bits (MulAut (Projectivization J)) ≤ budget (Nat.card X) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  letI := Implementer.finiteLinear K V
  have q : 2 ≤ Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  rcases r.presentation with h|⟨O,h⟩
  · subst J
    exact ordinary_bound (by omega : 4 < finrank K V) ρ k
  subst J
  have d := FullDegree.gain hi ρ k
  have lower : 64 ≤ Nat.card K ^ (finrank K V - 3) := (show 64 ≤ 2^6 by decide).trans
    ((Nat.pow_le_pow_left q 6).trans (Nat.pow_le_pow_right Nat.card_pos (by omega)))
  refine ⟨by omega,?_⟩
  by_cases a : 11 ≤ finrank K V ∨ 3 ≤ Nat.card K
  · exact polar_log hi q a d (polar_order O hi r) Nat.card_pos
  push Not at a
  have two : Nat.card K = 2 := by omega
  obtain ⟨l,h⟩ := FullDegree.binary_even O two
  have t : finrank K V = 10 := by omega
  rw [t,two] at d
  exact ten_log (by omega) (ten_order O r t two) Nat.card_pos

end QIso.Supplement.Index

namespace QIso.Supplement
open Primitive Factors
universe u

theorem LinearImage.order {T X : Type u} [Group T] [IsSimpleGroup T] [Finite X]
    (h : LinearImage T) (na : Diagonal.Nonabelian T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ bits (MulAut T) ≤ budget (Nat.card X) := by
  obtain ⟨F,_,_,m,r,⟨e⟩⟩ := h.projective na
  have d : 4 < Module.finrank F (Fin m → F) := by rw [Module.finrank_pi,Fintype.card_fin]; omega
  have b := Index.ordinary_bound d (ρ.comp e.symm.toMonoidHom) (k.comp e.symm.injective)
  unfold bits
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  exact b

theorem ClassicalFrom.order {T X : Type u} [Group T] [Finite X] (h : ClassicalFrom 9 T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ bits (MulAut T) ≤ budget (Nat.card X) := by
  obtain ⟨K,V,_,_,_,_,_,J,r,m,⟨e⟩⟩ := h
  have b := Index.model_bound r m (ρ.comp e.symm.toMonoidHom) (k.comp e.symm.injective)
  unfold bits
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  exact b

theorem LargeClassical.order {T X : Type u} [Group T] [Finite X] (h : LargeClassical T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ bits (MulAut T) ≤ budget (Nat.card X) :=
  ClassicalFrom.order (h.weaken (by decide)) ρ k

end QIso.Supplement
