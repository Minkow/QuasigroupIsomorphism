import Quasigroup.AxisRankCopies

/-! The index of the simultaneous fixed subgroup is at most the product of the three moved sizes. Keep the proof independent of how the three elements were selected. -/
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

def values : M →+ (∀ i, (D i).range) where
  toFun x i := ⟨D i x,x,rfl⟩
  map_zero' := funext fun i => Subtype.ext (map_zero (D i))
  map_add' x y := funext fun i => Subtype.ext (map_add (D i) x y)

theorem joint (x : M) : x ∈ (values D).ker ↔ ∀ i, D i x = 0 := by
  rw [AddMonoidHom.mem_ker]
  exact ⟨fun h i => congrArg Subtype.val (congrFun h i),fun h => funext fun i => Subtype.ext (h i)⟩

variable [Finite M]

theorem index [Fintype I] : (values D).ker.index ≤ ∏ i, Nat.card (D i).range := by
  rw [AddSubgroup.index_ker,←Nat.card_pi]
  exact Nat.card_le_card_of_injective _ (values D).range.subtype_injective

theorem three (D : Fin 3 → End M) {r b : ℕ}
    (fixed : Nat.card (values D).ker ≤ b)
    (move : ∀ i, Nat.card (D i).range ^ r ≤ Nat.card M^2) :
    Nat.card M ^ r ≤ b^r * Nat.card M^6 := by
  have h := (values D).ker.card_mul_index
  have u := h.symm.trans_le (Nat.mul_le_mul fixed (index D))
  refine (Nat.pow_le_pow_left u r).trans ?_
  rw [mul_pow,←Finset.prod_pow]
  apply Nat.mul_le_mul_left
  refine (Finset.prod_le_prod' (s := univ) (fun i _ => move i)).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,←pow_mul]

end QIso.AxisRank

