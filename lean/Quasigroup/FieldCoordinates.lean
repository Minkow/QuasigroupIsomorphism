import Quasigroup.FrobeniusFixed

/-! When the extension degree equals the matrix size, a faithful
field action on the representation is the regular action. The
coordinates here are used to prove a statement in the abstract ring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module SmallRoots
universe u v w t
variable {K : Type u} [Field K] [Finite K] {L : Type v} [Field L] [Finite L] [Algebra K L]
variable {V : Type w} [AddCommGroup V] [Module K V] (ι : L →ₐ[K] End K V)

structure Model (ι : L →ₐ[K] End K V) where
  e : L ≃ₗ[K] V
  scalar : ∀ x z, ι x (e z) = e (x*z)

omit [Finite K] in
theorem model [FiniteDimensional K V] [Nontrivial V] (dim : finrank K L = finrank K V) :
    Nonempty (Model ι) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  letI : FiniteDimensional K L := Module.Finite.of_finite
  let f : L →ₗ[K] V := (LinearMap.applyₗ v).comp ι.toLinearMap
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a ha
    by_contra ne
    have z : ι a⁻¹ (ι a v) = 0 :=
      (congrArg (ι a⁻¹) ha).trans (map_zero _)
    rw [← End.mul_apply,← map_mul,inv_mul_cancel₀ ne,map_one,End.one_apply] at z
    exact hv z
  let e := LinearEquiv.ofBijective f
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  refine ⟨e,?_⟩
  intro x z
  change ι x (ι z v) = ι (x*z) v
  rw [map_mul,End.mul_apply]

def Twisted (y : End K V) := ∀ x, y * ι x = ι (x ^ Nat.card K) * y

namespace Model
variable {ι} (D : Model ι)
include D

theorem possible : ∃ y ≠ (0 : End K V), Twisted ι y := by
  letI := Fintype.ofFinite K
  letI : FiniteDimensional K L := Module.Finite.of_finite
  let f := (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toLinearMap
  let y := D.e.conj f
  have t (x : L) : y (D.e x) = D.e (x ^ Nat.card K) := by
    change D.e (f (D.e.symm (D.e x))) = _
    rw [D.e.symm_apply_apply,Nat.card_eq_fintype_card]
    exact congrArg D.e (congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic K L) x)
  refine ⟨y,?_,?_⟩
  · intro z
    have e := t 1
    rw [z,LinearMap.zero_apply,one_pow,← map_zero D.e,D.e.injective.eq_iff] at e
    exact zero_ne_one e
  intro a
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := D.e.surjective v
  rw [End.mul_apply,End.mul_apply,D.scalar,t,t,D.scalar,mul_pow]

omit [Finite K] [Finite L] in
theorem coefficient {y : End K V} (ne : y ≠ 0) (tw : Twisted ι y) :
    ∃ c : L, c ≠ 0 ∧ ∀ x, y (D.e x) = D.e (c*x^(Nat.card K)) := by
  obtain ⟨c,hc⟩ := D.e.surjective (y (D.e 1))
  have t (x : L) : y (D.e x) = D.e (c*x^(Nat.card K)) := by
    have q := LinearMap.congr_fun (tw x) (D.e 1)
    rw [End.mul_apply,End.mul_apply,D.scalar,mul_one,← hc,D.scalar,mul_comm _ c] at q
    exact q
  refine ⟨c,?_,t⟩
  intro z
  apply ne
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := D.e.surjective v
  rw [t,z,zero_mul,map_zero,LinearMap.zero_apply]

end Model
end QIso.CyclicMatrix
