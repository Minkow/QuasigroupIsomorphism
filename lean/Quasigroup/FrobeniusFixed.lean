import Quasigroup.DirectNorm

/-! The fixed-vector argument for the normalized Frobenius.
The large-degree root used here is needed only in the proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module SmallRoots
universe u v w t
variable {K : Type u} [Field K] [Finite K] {L : Type v} [Field L] [Finite L] [Algebra K L]

theorem fixed {a : L} (h : Algebra.norm K a = 1) :
    ∃ x : L, x ≠ 0 ∧ a*x^(Nat.card K) = x := by
  letI : FiniteDimensional K L := Module.Finite.of_finite
  have ne : a ≠ 0 := Algebra.norm_ne_zero_iff.mp (h ▸ one_ne_zero)
  let m := geometric (Nat.card K) (finrank K L)
  have card : Nat.card Lˣ = m*(Nat.card K-1) := by
    rw [Nat.card_units,Nat.mul_comm,order Nat.card_pos,Module.natCard_eq_pow_finrank (K := K)]
  let u := Units.mk0 a ne
  have power : u^m = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change a^(∑ i ∈ Finset.range (finrank K L), Nat.card K ^ i) = 1
    rw [← FiniteField.algebraMap_norm_eq_pow_sum,h,map_one]
  obtain ⟨x,hx⟩ := legal card (dvd_refl _) power
  have eq : u * (x⁻¹)^(Nat.card K) = x⁻¹ := by
    conv_lhs => arg 2; arg 2; rw [← Nat.sub_add_cancel (Nat.card_pos (α := K) : 1 ≤ Nat.card K)]
    rw [pow_succ,inv_pow,hx,mul_inv_cancel_left]
  exact ⟨x⁻¹.val,x⁻¹.ne_zero,congrArg Units.val eq⟩

theorem moves (dim : 1 < finrank K L) : ∃ x : L, x^(Nat.card K) ≠ x := by
  letI := Fintype.ofFinite K
  letI : FiniteDimensional K L := Module.Finite.of_finite
  by_contra! h
  have id : FiniteField.frobeniusAlgEquivOfAlgebraic K L = 1 := by
    apply AlgEquiv.ext
    intro x
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,← Nat.card_eq_fintype_card]
    exact h x
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L,id,orderOf_one] at dim
  exact (lt_irrefl _ dim)

end QIso.CyclicMatrix
