import Quasigroup.FieldCoordinates

/-! Read the norm scalar from a power in the input algebra. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module SmallRoots
universe u v w t
variable {K : Type u} [Field K] [Finite K] {L : Type v} [Field L] [Finite L] [Algebra K L]
variable {V : Type w} [AddCommGroup V] [Module K V] (ι : L →ₐ[K] End K V)

namespace Model
variable {ι} (D : Model ι) {y : End K V} {c : L}
    (act : ∀ x, y (D.e x) = D.e (c*x^(Nat.card K)))
include act

omit [Finite K] [Finite L] in
theorem powers (n : ℕ) (x : L) :
    (y^n) (D.e x) = D.e (c^geometric (Nat.card K) n * x^(Nat.card K ^ n)) := by
  induction n generalizing x with
  | zero => simp [geometric]
  | succ n ih =>
    rw [pow_succ,End.mul_apply,act,ih,mul_pow,← pow_mul,pow_succ' (Nat.card K),
      ← mul_assoc,← pow_add,geometric,geometric,Finset.sum_range_succ]

omit [Finite K] in
theorem scalar_power : y ^ finrank K L = algebraMap K (End K V) (Algebra.norm K c) := by
  letI : FiniteDimensional K L := Module.Finite.of_finite
  letI := Fintype.ofFinite L
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := D.e.surjective v
  rw [D.powers act,← Module.natCard_eq_pow_finrank (K := K) (V := L),
    Nat.card_eq_fintype_card (α := L),FiniteField.pow_card,
    Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,End.one_apply,
    ← map_smul,Algebra.smul_def,FiniteField.algebraMap_norm_eq_pow_sum]
  rfl

theorem identity_impossible (dim : 1 < finrank K L) :
    y ≠ 1 := by
  intro h
  have id (x : L) : x = c*x^Nat.card K := D.e.injective (by simpa only [h,End.one_apply] using act x)
  have e := id 1
  rw [one_pow,mul_one] at e
  obtain ⟨x,hx⟩ := moves dim
  exact hx (by simpa only [← e,one_mul] using (id x).symm)

theorem singular (norm : Algebra.norm K c = 1) : ¬IsUnit (y - 1) := by
  obtain ⟨x,hx,p⟩ := fixed norm
  have u : (y-1) (D.e x) = 0 := by
    rw [LinearMap.sub_apply,End.one_apply,act,p,sub_self]
  intro unit
  have zero := ((End.isUnit_iff _).mp unit).1 (u.trans (map_zero _).symm)
  exact hx (D.e.injective (zero.trans (map_zero _).symm))

end Model
end QIso.CyclicMatrix
