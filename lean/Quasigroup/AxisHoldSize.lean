import Quasigroup.AxisHoldBlock

/-! The good-frame event has exact exponent k(2s+2k), even if the group index and the field vary with the instance. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisHold
open Matrix Glue.Frame Module AxisFrame SmallIndex
universe u v w t s
variable {K : Type v} [Field K] {I : Type w} [Fintype I] [DecidableEq I]
    {N : Type t} [Fintype N] [DecidableEq N] {J : Type s} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000

variable {P : Subgroup (SpecialLinearGroup N K)} (B : Block P)

theorem size_A : finrank K (A B) = B.s := by
  rw [A,LinearMap.finrank_range_of_inj
    (LinearMap.injective_of_comp_eq_id _ _ (tail B).valid),finrank_pi,Fintype.card_fin]

theorem size_C : finrank K (C B) = Fintype.card B.M := by
  rw [C,LinearMap.finrank_range_of_inj
    (LinearMap.injective_of_comp_eq_id _ _ (main B).valid),finrank_pi]

theorem codim : finrank K ((N → K) ⧸ C B) = B.s := by
  have m := (C B).finrank_quotient_add_finrank
  rw [finrank_pi,size_C] at m
  have n := B.dimension
  omega

theorem cost_eq (I : Type w) [Fintype I] :
    cost (I → K) (A B) (C B) = Fintype.card I*(2*B.s + 2*Fintype.card I) := by
  rw [cost,finrank_pi,size_A,codim,two_mul B.s]

omit [DecidableEq I] in
theorem chance [Finite K] (room : Fintype.card I + B.s ≤ Fintype.card B.M) :
    Nat.card (Pair K (I → K) (N → K)) ≤
      Nat.card K ^ (Fintype.card I*(2*B.s + 2*Fintype.card I)) *
        Nat.card {x : Pair K (I → K) (N → K) // Good (A B) (C B) x} := by
  have eq := density (A := A B) (B := C B) (F := I → K) (by rwa [finrank_pi,size_A,size_C])
  rw [cost_eq B I,←Nat.card_coe_set_eq] at eq
  exact eq

end QIso.AxisHold

