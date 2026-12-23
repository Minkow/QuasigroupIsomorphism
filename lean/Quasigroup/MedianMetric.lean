import Quasigroup.Subgroups

/-! An integer distance on the subgroup lattice. The logarithm is additive along a chain, but the computation needs no logarithms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Median
open Finset
universe u v w t s i j
variable {G : Type u} [AddCommGroup G] [Finite G] (A B C : AddSubgroup G)

def ratio := Nat.card A / Nat.card ↥(A ⊓ B)
def gap := ratio A B * ratio B A

omit [Finite G] in
theorem reduce : ratio A B * Nat.card ↥(A ⊓ B) = Nat.card A :=
  Nat.div_mul_cancel (AddSubgroup.card_dvd_of_le inf_le_left)

theorem ratio_pos : 0 < ratio A B :=
  Nat.div_pos (AddSubgroup.card_le_of_le inf_le_left) Nat.card_pos

theorem positive : 0 < gap A B := Nat.mul_pos (ratio_pos _ _) (ratio_pos _ _)

theorem left : ratio A B ≤ gap A B :=
  Nat.le_mul_of_pos_right _ (ratio_pos _ _)

omit [Finite G] in
theorem symmetry : gap A B = gap B A := mul_comm _ _

theorem right : ratio B A ≤ gap A B := (left _ _).trans_eq (symmetry _ _)

omit [Finite G] in
theorem clear_denominators :
    gap A B * Nat.card ↥(A ⊓ B)^2 = Nat.card A * Nat.card B := calc
  _ = (ratio A B * Nat.card ↥(A ⊓ B)) * (ratio B A * Nat.card ↥(B ⊓ A)) := by
    rw [inf_comm B A]
    unfold gap; ring
  _ = _ := by rw [reduce,reduce]

theorem fraction : gap A B = Nat.card A * Nat.card B / Nat.card ↥(A ⊓ B)^2 := by
  rw [← clear_denominators,Nat.mul_div_cancel _ (Nat.pow_pos Nat.card_pos)]

theorem pair :
    Nat.card ↥(A ⊓ B) * Nat.card ↥(B ⊓ C) ≤ Nat.card B * Nat.card ↥(A ⊓ C) := by
  rw [← Entropy.card_identity,mul_comm]
  exact Nat.mul_le_mul (AddSubgroup.card_le_of_le (sup_le inf_le_right inf_le_left))
    (AddSubgroup.card_le_of_le (inf_le_inf inf_le_left inf_le_right))

theorem step : ratio A C ≤ ratio A B * ratio B C := by
  apply Nat.le_of_mul_le_mul_right (c := Nat.card ↥(A ⊓ B) * Nat.card ↥(B ⊓ C))
    _ (Nat.mul_pos Nat.card_pos Nat.card_pos)
  calc
    _ ≤ ratio A C * (Nat.card B * Nat.card ↥(A ⊓ C)) :=
      Nat.mul_le_mul_left _ (pair A B C)
    _ = ratio A C * Nat.card ↥(A ⊓ C) * Nat.card B := by ring
    _ = Nat.card A * Nat.card B := by rw [reduce]
    _ = (ratio A B * Nat.card ↥(A ⊓ B)) * (ratio B C * Nat.card ↥(B ⊓ C)) :=
      by rw [reduce,reduce]
    _ = _ := by ring

theorem triangle : gap A C ≤ gap A B * gap B C :=
  (Nat.mul_le_mul (step A B C) (step C B A)).trans_eq (by unfold gap; ring)

end QIso.Median

