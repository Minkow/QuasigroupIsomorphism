import Quasigroup.FrobeniusTest

/-! A nonscalar fixed by Frobenius supplies a singular element.
Only scalars in the small base field need to be tried. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CommutativeScan
open Module Polynomial
universe u v w t
variable {F : Type u} [Field F] [Finite F] {B : Type v} [CommRing B] [Algebra F B]

variable [Nontrivial B]

theorem product (x : B) (h : power F B x = x) :
    ∃ c : F, ¬IsUnit (x - algebraMap F B c) := by
  letI := Fintype.ofFinite F
  have e := eq_prod_roots_of_splits_id (FieldRoot.split_ground (K := F))
  have r : (FieldRoot.ground F).roots = Finset.univ.val := by
    rw [FieldRoot.ground,Nat.card_eq_fintype_card,FiniteField.roots_X_pow_card_sub_X]
  rw [r] at e
  change FieldRoot.ground F = C (FieldRoot.ground F).leadingCoeff *
    (∏ c : F, (X - C c)) at e
  have van : aeval x (FieldRoot.ground F) = 0 := by
    rw [raised] at h
    rw [FieldRoot.ground,map_sub,map_pow,aeval_X,h,sub_self]
  rw [e,map_mul,aeval_C,map_prod] at van
  simp only [map_sub,aeval_X,aeval_C] at van
  by_contra! all
  have first := (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr
    (FieldRoot.nonzero F))).map (algebraMap F B)
  exact (first.mul (IsUnit.prod_iff.mpr (fun i _ => all i))).ne_zero van

omit [Nontrivial B] in
theorem exponent (x : B) (h : power F B x = x) (c : F) :
    (x - algebraMap F B c) ^ (Nat.card F) = x - algebraMap F B c := by
  letI := Fintype.ofFinite F
  have s : power F B (algebraMap F B c) = algebraMap F B c := by
    rw [raised,← map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]
  rw [← raised,map_sub,h,s]

omit [Nontrivial B] in
theorem inverse_test {x : B} {q : ℕ} (hq : 1 < q) (eq : x^q = x) :
    IsUnit x ↔ x^(q-1) = 1 := by
  constructor
  · intro u
    apply u.mul_left_cancel
    rw [← pow_succ',Nat.sub_add_cancel (by omega),eq,mul_one]
  intro a
  have b : x * x^(q-2) = 1 := by rw [← pow_succ',show q-2+1 = q-1 by omega,a]
  exact isUnit_of_mul_isUnit_left (b ▸ isUnit_one)

end QIso.CommutativeScan
