import Quasigroup.FieldUnitRoot

/-! Unconditional finite-field norm preimages. The mathematical
algorithm needs arithmetic, prime-field bases and polynomial gcd.
The polynomial API uses classical instances in this formalization. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SmallRoots
open Module
open scoped Classical
universe u v
variable {K : Type u} [Field K] [Finite K] (L : Type v) [Field L] [Finite L] [Algebra K L]

def preimage (v : Kˣ) : Lˣ × List ℕ :=
  extract (FieldRoot.prime L) (Nat.card K) (finrank K L) (embed K L v)

theorem direct (v : Kˣ) :
    Algebra.norm K (preimage L v).1.val = v.val ∧
    (preimage L v).2.length ≤ (Nat.card L).log2 ∧
    ∀ d ∈ (preimage L v).2, 2 ≤ d ∧ d ≤ finrank K L := by
  obtain ⟨sol,count,degrees⟩ := norm_preimage (L := L) (FieldRoot.prime_ok _) v
  refine ⟨sol,count.trans ?_,degrees⟩
  letI : FiniteDimensional K L := Module.Finite.of_finite
  have h := order (Finite.one_lt_card (α := K)).le (finrank K L)
  rw [← Module.natCard_eq_pow_finrank] at h
  have lower := Finite.one_lt_card (α := K)
  have high := (Nat.le_mul_of_pos_left (geometric (Nat.card K) (finrank K L))
    (by omega : 0 < Nat.card K - 1)).trans (h.le.trans (Nat.sub_le _ _))
  apply (Nat.le_log2 Nat.card_pos.ne').mpr
  have pos : 0 < geometric (Nat.card K) (finrank K L) := by
    have hL := Finite.one_lt_card (α := L)
    exact Nat.pos_of_mul_pos_left (h.symm ▸ (by omega : 0 < Nat.card L - 1))
  exact ((Nat.le_log2 pos.ne').mp le_rfl).trans high

def takeNorm (x : K) : L :=
  if hx : x ≠ 0 then (preimage L (Units.mk0 x hx)).1.val else 0

theorem right_inverse : Function.RightInverse (takeNorm L) (Algebra.norm K (S := L)) := by
  intro x
  rw [takeNorm]
  split
  · rename_i hx
    exact (direct L (Units.mk0 x hx)).1
  rename_i hx
  have := not_ne_iff.mp hx
  subst x
  letI : FiniteDimensional K L := Module.Finite.of_finite
  exact Algebra.norm_zero

end QIso.SmallRoots
