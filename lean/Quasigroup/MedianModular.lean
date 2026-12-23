import Quasigroup.MedianMetric

/-! All comparisons are integer products. An intersection distributes over a meet and contains the join of the two intersections on the join side. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Median
open Finset
universe u v w t s i j
variable {G : Type u} [AddCommGroup G] [Finite G] (A B C : AddSubgroup G)

theorem intersections :
    Nat.card ↥(A ⊓ C) * Nat.card ↥(B ⊓ C) ≤
      Nat.card ↥((A ⊓ B) ⊓ C) * Nat.card ↥((A ⊔ B) ⊓ C) := by
  rw [← Entropy.card_identity]
  apply Nat.mul_le_mul
  · apply AddSubgroup.card_le_of_le
    exact le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right)
  apply AddSubgroup.card_le_of_le
  exact sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)

omit [Finite G] in
theorem two_terms :
    gap A C * gap B C * (Nat.card ↥(A ⊓ C) * Nat.card ↥(B ⊓ C))^2 =
      Nat.card A * Nat.card B * Nat.card C^2 := calc
  _ = (gap A C * Nat.card ↥(A ⊓ C)^2) * (gap B C * Nat.card ↥(B ⊓ C)^2) := by ring
  _ = _ := by rw [clear_denominators,clear_denominators]; ring

theorem submodular : gap (A ⊓ B) C * gap (A ⊔ B) C ≤ gap A C * gap B C := by
  apply Nat.le_of_mul_le_mul_right (c := (Nat.card ↥(A ⊓ C) * Nat.card ↥(B ⊓ C))^2)
    _ (Nat.pow_pos (Nat.mul_pos Nat.card_pos Nat.card_pos))
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (intersections A B C) 2)).trans_eq
  rw [two_terms,two_terms,Entropy.card_identity]

variable {I : Type v} (F : Finset I) (S : I → AddSubgroup G)

def score (Z : AddSubgroup G) := ∏ i ∈ F, gap Z (S i)

theorem score_pos : 0 < score F S A := prod_pos fun _ _ => positive _ _

theorem score_submod :
    score F S (A ⊓ B) * score F S (A ⊔ B) ≤ score F S A * score F S B := by
  unfold score
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod' fun _ _ => submodular _ _ _

end QIso.Median

