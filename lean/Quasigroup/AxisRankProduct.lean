import Quasigroup.AxisRankOverlap

/-! The successive overlaps form a direct sum inside the group. The new parts telescope. Together they cost at most the square of the group order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisRank
open Finset
universe u v w
variable {M : Type v} [AddCommGroup M] {I : Type u}
local notation "End" => AddMonoid.End
variable (D : I → End M)
set_option maxHeartbeats 870000

variable [Finite M] {D} (h : Cubic D) {i : I} {s : Finset I}

omit [Finite M] in
theorem append : total D (insert i s) = (D i).range ⊔ total D s := by
  exact Finset.iSup_insert i s (fun j => (D j).range)

include h

theorem gain (fresh : i ∉ s) :
    Nat.card ↥((D i).range ⊓ total D s) * Nat.card (safe D s) ≤ Nat.card (safe D (insert i s)) := by
  have free : (D i).range ⊓ total D s ⊓ safe D s = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right (safe D s) inf_le_left).trans (disjoint h fresh).le)
  rw [←Entropy.card_identity,free,AddSubgroup.card_bot,one_mul]
  apply AddSubgroup.card_le_of_le
  refine sup_le (overlap h fresh) (le_iInf₂ fun j hj => ?_)
  exact iInf₂_le j (fun e => hj (mem_insert_of_mem e))

theorem count (s : Finset I) :
    ∏ i ∈ s, Nat.card (D i).range ≤ Nat.card (total D s) * Nat.card (safe D s) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Nat.mul_pos Nat.card_pos Nat.card_pos
  | @insert i s fresh ih =>
    rw [prod_insert fresh,append]
    refine (Nat.mul_le_mul_left _ ih).trans ?_
    rw [←mul_assoc,←Entropy.card_identity,mul_comm (Nat.card ↥((D i).range ⊓ total D s)),mul_assoc]
    exact Nat.mul_le_mul_left _ (gain h fresh)

theorem product (s : Finset I) :
    ∏ i ∈ s, Nat.card (D i).range ≤ Nat.card M ^ 2 := by
  rw [sq]
  exact (count h s).trans (Nat.mul_le_mul
    (Nat.card_le_card_of_injective _ (total D s).subtype_injective)
    (Nat.card_le_card_of_injective _ (safe D s).subtype_injective))

end QIso.AxisRank

