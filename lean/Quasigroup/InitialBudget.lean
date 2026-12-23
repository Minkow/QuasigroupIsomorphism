import Quasigroup.BatchOrder

/-! Explicit sizes at the actual entry to the recursion.
The coordinate count and the log of the total kernel order are
different quantities. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Equiv Active Finset
universe u v w t
variable {α G : Type u} [Group G] {P : Table α} {V : Family P}
    {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}

namespace Base
variable (U : Base V G)

variable (c : Paint α arity τ)

variable [Fintype α] {k n : ℕ}

variable {l a : ℕ} (small : ∀ x, Small P ↑V.H.S V.E (2^k*V.H.S.card) x)

abbrev factors (i : V.Names) := ↥(U.slot c i)

include small

theorem row_bound (limit : Fintype.card α ≤ n) (J : V.Strip a) :
    Nat.card (Tuple (U.factors c) J.val) ≤ n^(k*a) := by
  haveI : Nonempty α := ⟨V.H.present.choose⟩
  rw [Tuple,Nat.card_pi,pow_mul]
  have b := prod_le_prod' (s := univ) (fun i _ => U.order c small limit (i : ↥J.val).val)
  rw [prod_const,card_univ,Fintype.card_coe] at b
  exact b.trans (Nat.pow_le_pow_right (pow_pos (Fintype.card_pos.trans_le limit) _) J.property.2)

theorem cap (limit : Fintype.card α ≤ 2^l) :
    stock (U.factors c) ≤ (fun _ => (k : ℝ)*l) := by
  intro i
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (U.order c small limit i))
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num),mul_one] at h
  exact h

theorem product_size (limit : Fintype.card α ≤ 2^l) :
    Nat.log2 (size (U.factors c)) ≤ l*k*Fintype.card α := by
  have b := prod_le_prod' (s := univ) (fun i _ => U.order c small limit i)
  rw [prod_const,card_univ,← pow_mul,← pow_mul,← Nat.mul_assoc] at b
  have card : Fintype.card V.Names ≤ Fintype.card α :=
    Fintype.card_le_of_surjective V.label Quotient.mk_surjective
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine (Nat.log2_self_le (Nat.card_pos (α := ∀ i, U.factors c i)).ne').trans ?_
  rw [Nat.card_pi]
  exact b.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ card))

end Base
end QIso.Glue.Family
