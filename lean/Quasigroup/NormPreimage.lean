import Quasigroup.GeometricExponent

/-! A finite-field norm preimage with no prime factor search. Supply
a root operation only for equations known to have a root. -/
set_option autoImplicit false
namespace QIso.SmallRoots
open Module
universe u v
variable {K : Type u} [Field K] [Finite K] {L : Type v} [Field L] [Finite L] [Algebra K L]

abbrev embed (K L : Type*) [Field K] [Field L] [Algebra K L] : Kˣ →* Lˣ :=
  Units.map (algebraMap K L).toMonoidHom

theorem norm_preimage {root : ℕ → Lˣ → Lˣ} (check : RootTest (finrank K L) root) (v : Kˣ) :
    let a := extract root (Nat.card K) (finrank K L) (embed K L v)
    Algebra.norm K a.1.val = v.val ∧
      a.2.length ≤ (geometric (Nat.card K) (finrank K L)).log2 ∧
      ∀ d ∈ a.2, 2 ≤ d ∧ d ≤ finrank K L := by
  letI : FiniteDimensional K L := Module.Finite.of_finite
  have ord : Nat.card Lˣ = Nat.card K ^ finrank K L - 1 := by
    rw [Nat.card_units,Module.natCard_eq_pow_finrank (K := K) (V := L)]
  have h : embed K L v ^ (Nat.card K - 1) = 1 := by
    rw [← Nat.card_units,← map_pow,pow_card_eq_one',map_one]
  obtain ⟨p,s,t⟩ := extract_ok Nat.card_pos finrank_pos ord check (embed K L v) h
  refine ⟨?_,s,t⟩
  apply (algebraMap K L).injective
  rw [FiniteField.algebraMap_norm_eq_pow_sum,← Units.val_pow_eq_pow_val]
  exact congrArg Units.val p

end QIso.SmallRoots
