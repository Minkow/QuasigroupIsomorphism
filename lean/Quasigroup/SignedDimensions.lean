import Quasigroup.SignedFrameTests

/-! Charge one half of a signed space in prime-field dimensions.
The same parameter controls its vector count and all doubled carriers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Module Congruence Parabolic
universe u v w t l r m i j
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Module (ZMod p) K] [Finite K]
  {I : Type v} [Fintype I] {C : Set I} {m n h a b : ℕ}

def halfRank (p : ℕ) [Fact p.Prime] (I K : Type*) [Fintype I] [Field K] [Module (ZMod p) K] :=
  Fintype.card I * finrank (ZMod p) K

theorem half_pi :
    finrank (ZMod p) (I → K) = halfRank p I K := by
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  rw [finrank_pi_fintype]
  simp [halfRank]

theorem signed_rank : finrank (ZMod p) (V I K) = 2 * halfRank p I K := by
  letI : FiniteDimensional (ZMod p) (I → K) := Module.Finite.of_finite
  rw [finrank_prod,half_pi,two_mul]

theorem block_rank : finrank (ZMod p) (Block I K) = 4 * halfRank p I K := by
  letI : FiniteDimensional (ZMod p) (V I K) := Module.Finite.of_finite
  rw [finrank_prod,signed_rank]
  omega

theorem signed_card : Nat.card (V I K) = p^(2 * halfRank p I K) := by
  letI : FiniteDimensional (ZMod p) (V I K) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card,signed_rank]

omit [Finite K] in
theorem restrict_rank (C : Set I) : halfRank p C K ≤ halfRank p I K :=
  Nat.mul_le_mul_right _ (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

omit [Finite K] in
theorem degree_le (size : 1 ≤ Fintype.card I) (bound : halfRank p I K ≤ m) :
    finrank (ZMod p) K ≤ m :=
  (Nat.le_mul_of_pos_left _ size).trans bound

theorem rank_pos (size : 1 ≤ Fintype.card I) (bound : halfRank p I K ≤ m) :
    0 < m := by
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  exact (Module.finrank_pos (R := ZMod p) (M := K)).trans_le (degree_le size bound)

omit [Finite K] in
theorem count_bound (form : Bool) (size : 1 ≤ Fintype.card I) (bound : halfRank p I K ≤ m) :
    Fintype.card (Tags p K form) ≤ 3*m := by
  rw [tag_count]
  exact Nat.mul_le_mul (by split <;> decide) (degree_le size bound)

end QIso.Signed
