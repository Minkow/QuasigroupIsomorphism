import Quasigroup.ReduceModule
import Mathlib.RingTheory.SimpleRing.Matrix

/-! At dimension m the representation is the answer. In every
larger dimension it admits a computable invariant cut. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixModule
open Module
universe u v w
variable {K : Type u} [Field K] [Finite K] {A : Type v} [Ring A] [Nontrivial A] [Finite A] [Algebra K A]
    {W : Type u} [AddCommGroup W] [Module K W] (ρ : A →ₐ[K] End K W)
variable [Finite W] [Nontrivial W] {m : ℕ} [NeZero m]
    (model : Nonempty (Matrix (Fin m) (Fin m) K ≃ₐ[K] A))

include model ρ

omit [Finite A] [Finite K] [Nontrivial A] in
theorem minimum : m ≤ finrank K W := by
  obtain ⟨E⟩ := model
  letI := nonempty ρ E
  letI : FiniteDimensional K (U ρ E) := Module.Finite.of_finite
  rw [size ρ E]
  exact Nat.le_mul_of_pos_right m finrank_pos

omit ρ [NeZero m] [Finite A] [Finite K] [Nontrivial A] in
theorem square : finrank K A = m*m := by
  obtain ⟨E⟩ := model
  have e : A ≃ₐ[K] End K (Fin m → K) := E.symm.trans Matrix.toLinAlgEquiv'
  rw [e.toLinearEquiv.finrank_eq]
  change finrank K ((Fin m → K) →ₗ[K] (Fin m → K)) = m*m
  rw [finrank_linearMap,finrank_pi,Fintype.card_fin]

omit [Finite K] in
theorem bijective (fit : finrank K W = m) : Function.Bijective ρ := by
  letI : FiniteDimensional K W := Module.Finite.of_finite
  letI : FiniteDimensional K A := Module.Finite.of_finite
  have dim : finrank K A = finrank K (End K W) := by
    change finrank K A = finrank K (W →ₗ[K] W)
    rw [square model,finrank_linearMap,fit]
  obtain ⟨E⟩ := model
  letI : IsSimpleRing A := IsSimpleRing.of_surjective E.toRingEquiv.toRingHom
    inferInstance E.surjective
  have inj : Function.Injective ρ.toLinearMap := ρ.toRingHom.injective
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

omit model in
def splitter : commutant ρ :=
  letI := finite_commutant ρ
  CyclicMatrix.findDivisor K (commutant ρ)

omit [Finite A] [Nontrivial A] in
theorem proper (large : finrank K W ≠ m) : Nontrivial ↥(shorter ρ (splitter ρ)) := by
  obtain ⟨E⟩ := model
  letI := finite_commutant ρ
  letI := nonempty ρ E
  letI : FiniteDimensional K (U ρ E) := Module.Finite.of_finite
  have positive : 0 < finrank K (U ρ E) := finrank_pos
  have many : 1 < finrank K (U ρ E) := by
    by_contra h
    have t : finrank K (U ρ E) = 1 := by omega
    exact large (by rw [size ρ E,t,Nat.mul_one])
  obtain ⟨ne,bad⟩ := CyclicMatrix.divisor (standard ρ E) many
  exact smaller ρ _ ne bad

end QIso.MatrixModule
