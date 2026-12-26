import Supplement.PolarIndex.Minimum
import Supplement.Index.MatrixOrder

/-!
# A direct comparison with the least index

Counting semilinear similitudes gives a full automorphism estimate
in a wider range than squaring the order of the simple group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarIndex
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V}
  {T : Type v} [Group T]

theorem aut_margin {n : ℕ} (lo : 7 ≤ n) (hi : n ≤ 72) :
    n*(n+1)+4 ≤ (n-6)*80 := by
  have a : n = 7+(n-7) := by omega
  have b : n-6 = 1+(n-7) := by omega
  have c : n-7 ≤ 65 := by omega
  rw [b]
  conv_lhs => rw [a]
  nlinarith [Nat.mul_le_mul_left (n-7) c]

theorem direct [Finite T] [IsSimpleGroup T] (lo : 17 ≤ finrank K V) (hi : finrank K V ≤ 72)
    (e : T ≃* Projectivization (fullGroup O)) :
    Nat.card (MulAut T) ≤ leastIndex T ^ 40 := by
  have h : 7 ≤ finrank K V := by omega
  have k : Nat.card K ^ (finrank K V-6) ≤ leastIndex T :=
    (Nat.pow_le_pow_right Nat.card_pos (le_max_right _ _)).trans (minimum h e)
  have a := (Index.polar_order O lo (Forms.classify O)).trans
    (Nat.pow_le_pow_right Nat.card_pos (aut_margin h hi))
  rw [pow_mul] at a
  have b := a.trans (Nat.pow_le_pow_left k 80)
  rw [←Nat.card_congr (MulAut.congr e).toEquiv] at b
  apply le_of_not_gt
  intro m
  have r := Nat.pow_lt_pow_left m (by decide : 2 ≠ 0)
  rw [←pow_mul] at r
  exact r.not_ge b

end QIso.Supplement.PolarIndex
