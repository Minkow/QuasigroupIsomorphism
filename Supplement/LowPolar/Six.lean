import Supplement.LowPolar.Order
import Supplement.LowPolar.Levi

/-!
# The intrinsic test for five and six dimensions

A long element suffices in dimension five and for the improved
six-dimensional bound. In the remaining case the minimum index
comes from the linear group on a maximal split subspace.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

variable [Finite T] [IsSimpleGroup T]

omit [Finite T] [IsSimpleGroup T] in
theorem triangular (e : T ≃* Projectivization (fullGroup O)) {d : ℕ}
    (h : finrank K V * (finrank K V + 1) ≤ d * 2) : Nat.card T ≤ Nat.card K ^ d := by
  apply le_of_not_gt
  intro z
  have r := Nat.pow_lt_pow_left z (by decide : 2 ≠ 0)
  rw [←pow_mul] at r
  exact r.not_ge ((PolarIndex.order e).trans (Nat.pow_le_pow_right Nat.card_pos h))

omit [Finite T] in
theorem small (m : finrank K V ≤ 6) (e : T ≃* Projectivization (fullGroup O))
    (s : Nat.card K ≤ 3) : Threshold.Square T := by
  have b := triangular (d := 21) e ((Nat.mul_le_mul m (Nat.succ_le_succ m)).trans (by decide))
  refine ⟨1,(b.trans (Nat.pow_le_pow_left s _)).trans ?_⟩
  have t : 2^40 ≤ Threshold.height (1 : T) := le_max_left _ _
  exact le_trans (by decide : 3^21 ≤ (2^40)^20) (Nat.pow_le_pow_left t 20)

omit [Finite V] in
theorem long_bound (C : Chart O 2) (large : 3 < Nat.card K)
    (e : T ≃* Projectivization (fullGroup O)) (b : Nat.card T ≤ 16 * Nat.card K ^ 19) :
    Threshold.Square T := by
  obtain ⟨t,k⟩ := long C large (by decide) e
  have l : orderOf t ≤ Threshold.height t := le_trans (le_max_right _ _) (le_max_right _ _)
  have a : 16*3^19 ≤ Threshold.height t := le_trans (by decide : 16*3^19 ≤ 2^40) (le_max_left _ _)
  have q : Nat.card K ≤ 3*Threshold.height t := by omega
  refine ⟨t,b.trans ((Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left q 19)).trans ?_)⟩
  rw [mul_pow,←mul_assoc,pow_succ' (Threshold.height t) 19]
  exact Nat.mul_le_mul_right _ a

theorem five_six (lo : 5 ≤ finrank K V) (hi : finrank K V ≤ 6)
    (e : T ≃* Projectivization (fullGroup O)) : Threshold.Square T := by
  rcases le_or_gt (Nat.card K) 3 with s|s
  · exact small hi e s
  obtain ⟨C⟩ := PolarIndex.chart O 2 (by omega)
  rcases lt_or_eq_of_le hi with d|d
  · apply long_bound C s e
    have b := triangular (d := 19) e ((Nat.mul_le_mul (show finrank K V ≤ 5 by omega)
      (by omega : finrank K V + 1 ≤ 6)).trans (by decide))
    exact b.trans (Nat.le_mul_of_pos_left _ (by decide))
  by_cases t : SplitCase O
  · obtain ⟨D⟩ := full_chart t 3 (by omega)
    have k : Nat.card K ^ 2 ≤ Threshold.height (1 : T) :=
      (index D s (by decide) e).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    refine ⟨1,le_trans ?_ (Nat.pow_le_pow_left k 20)⟩
    rw [←pow_mul]
    apply triangular e
    rw [d]; decide
  unfold SplitCase Hyperbolic.Twisted at t
  push_neg at t
  exact long_bound C s e (two_savings d t.1 t.2 e)

end QIso.Supplement.LowPolar
