import Supplement.LinearQuotient.Faithful
import Supplement.Realization.LinearCase
import Supplement.ProjectiveTransport

/-!
# Simple images in linear coordinates

In dimension two the projective line has q+1 points. A nonabelian
simple image forces q > 3, so the same determinant and perfection
identities apply as in larger dimensions.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Subgroup Recognition Module
open _root_.Matrix (SpecialLinearGroup)
universe v
variable {K V T : Type v} [Field K] [AddCommGroup V] [Module K V] [Group T]

namespace SL

theorem projective_size {n m q : ℕ} (large : 5 ≤ m) (field : 1 < q)
    (count : m*(q-1)+1 = q^n) : 2 < n ∨ n = 2 ∧ 3 < q := by
  by_cases h : 2 < n
  · exact Or.inl h
  right
  have nh : n = 2 := by
    by_contra v
    have d := Nat.pow_le_pow_right (Nat.zero_lt_of_lt field) (show n ≤ 1 by omega)
    rw [pow_one] at d
    have t := Nat.mul_le_mul_right (q-1) large
    omega
  rw [nh] at count
  have e : (q+1)*(q-1)+1 = q^2 := by
    rw [Nat.mul_sub,mul_one,add_mul,one_mul,sq]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) q
    rw [sq] at this
    omega
  have f := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt field)
    (Nat.add_right_cancel (count.trans e.symm))
  exact ⟨nh,by omega⟩

variable [Finite K] {n : ℕ} [IsSimpleGroup T]

theorem det_model (na : Diagonal.Nonabelian T) (π : SpecialLinearGroup (Fin n) K →* T)
    (surj : Function.Surjective π) :
    Nonempty (T ≃* (DetOne K (Fin n → K) ⧸ center (DetOne K (Fin n → K)))) :=
  ⟨(QuotientGroup.quotientKerEquivOfSurjective π surj).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (kernel na surj)).trans (centralQuotient coordinates))⟩

theorem projective (na : Diagonal.Nonabelian T) (π : SpecialLinearGroup (Fin n) K →* T)
    (surj : Function.Surjective π) :
    (2 < n ∨ n = 2 ∧ 3 < Nat.card K) ∧
    Nonempty (T ≃* Realization.LinearQuotient K (Fin n → K)) := by
  obtain ⟨e⟩ := det_model na π surj
  have q := ordinary_formula K (Fin n → K)
  dsimp only at q
  rw [finrank_pi,Fintype.card_fin] at q
  have h := projective_size (degree na e.symm) Finite.one_lt_card q
  have d : 2 < finrank K (Fin n → K) ∨ 3 < Nat.card K := by
    rw [finrank_pi,Fintype.card_fin]
    exact h.imp_right And.right
  refine ⟨h,?_⟩
  unfold Realization.LinearQuotient Recognition.Special
  rw [special_derived_of d]
  exact ⟨e⟩

end SL

theorem SLImage.projective [IsSimpleGroup T] (l : SLImage T) (na : Diagonal.Nonabelian T) :
    ∃ (F : Type v) (_ : Field F) (_ : Finite F) (n : ℕ), (2 < n ∨ n = 2 ∧ 3 < Nat.card F) ∧
      Nonempty (T ≃* Realization.LinearQuotient F (Fin n → F)) := by
  obtain ⟨K,_,_,n,π,s⟩ := l
  exact ⟨K,inferInstance,inferInstance,n,SL.projective na π s⟩

end QIso.Supplement
