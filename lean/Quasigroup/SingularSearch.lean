import Quasigroup.NonScalar

/-! A single recursive call in the smaller centralizer. All fields
produced by adjoining elements of A live in the universe of A. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module CommutativeScan
universe u v

def run (n : ℕ) (K A : Type u) [Field K] [Finite K] [Ring A] [Finite A]
    [Algebra K A] [Nontrivial A] (m : ℕ) : A :=
  match n with
  | 0 => 0
  | k+1 =>
    if h : NonScalar K A then
      match chooseField h with
      | .singular x _ _ => x
      | @Alternative.extension _ _ _ _ _ L _fld _fin _alg φ _ =>
        if finrank K L = m then
          letI : FiniteDimensional K L := Module.Finite.of_finite
          solveTwist φ (finBasis K L)
        else
          letI := scalars φ
          (sub φ).val (run k L (Central φ) (m / finrank K L))
    else 0

variable {K A : Type u} [Field K] [Finite K] [Ring A] [Finite A] [Algebra K A] [Nontrivial A]
    {V : Type v} [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V]
    (E : A ≃ₐ[K] End K V)
include E

theorem correct (n : ℕ) (m : ℕ) (deg : finrank K V = m)
    (big : 1 < m) (fuel : m < 2^(n+1)) : run n K A m ≠ 0 ∧ ¬IsUnit (run n K A m) := by
  induction n generalizing K A m with
  | zero => norm_num at fuel; omega
  | succ k ih =>
    letI : FiniteDimensional K V := Module.Finite.of_finite
    have ns := outside E (deg.symm ▸ big)
    rw [run,dif_pos ns]
    cases chooseField ns with
    | singular x ne bad => exact ⟨ne,bad⟩
    | @extension L fld fin alg φ lower =>
      by_cases eq : finrank K L = m
      · letI : FiniteDimensional K L := Module.Finite.of_finite
        simp only [if_pos eq]
        exact maximal φ (finBasis K L) E lower (eq.trans deg.symm)
      simp only [if_neg eq]
      letI := scalars φ
      letI := onSpace φ E
      have d : finrank K L * finrank L V = m := (dimensions φ E).trans deg
      have halve : 2 * finrank L V ≤ m :=
        (Nat.mul_le_mul_right _ lower).trans d.le
      have smaller : finrank L V < 2^(k+1) := by
        rw [pow_succ] at fuel
        omega
      have size : 1 < finrank L V := by
        by_contra! w
        have test : finrank L V = 0 ∨ finrank L V = 1 := by omega
        rcases test with z|z <;> rw [z] at d <;> simp at d <;> omega
      have div : m / finrank K L = finrank L V :=
        d ▸ Nat.mul_div_cancel_left _ (by omega : 0 < finrank K L)
      rw [div]
      obtain ⟨ne,bad⟩ := ih (centralModel φ E) _ rfl size smaller
      refine ⟨(map_ne_zero_iff (sub φ).val Subtype.val_injective).mpr ne,?_⟩
      exact fun h => bad (reflects (f := (sub φ).val.toRingHom.toMonoidHom) Subtype.val_injective h)

end QIso.CyclicMatrix
