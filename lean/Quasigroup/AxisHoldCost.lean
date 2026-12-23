import Quasigroup.AxisHoldPrice

/-! One codimension estimate controls both the size of the retained group and the fraction of admissible conjugators. -/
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

variable {l d r b n y i s k : ℕ}

variable [Finite K] (h : Ample (Fintype.card N) (Nat.card K) d r b)

include h
theorem budget (P : Subgroup (SpecialLinearGroup N K)) (idx : P.index ≤ 2^d)
    (few : k ≤ 5) :
    ∃ B : Block P, 6*r ≤ Fintype.card B.M ∧ k+B.s ≤ Fintype.card B.M ∧
      Nat.card K ^ (k*(2*B.s+2*k)) ≤ 2^(3600*b) := by
  have low : 2 ≤ Nat.card K := Finite.one_lt_card
  obtain ⟨y,hy,small,power,upper⟩ := field_bound low h.field
  have full := h.space
  have w := h.copies
  have m : (b:ℝ)/y ≤ b :=
    div_le_self (by positivity) (by exact_mod_cast hy)
  have n : 200*(1+(b:ℝ)/y) ≤ Fintype.card N := by
    have x : (200:ℝ)*(1+b) ≤ Fintype.card N := by
      exact_mod_cast (show 200*(1+b) ≤ Fintype.card N by omega)
    linarith
  obtain ⟨B,e⟩ := linear_support P (by positivity) n
    (index_bound low hy power idx (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) h.group)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm] at e
  have loss : y*B.s ≤ 168*b := by exact_mod_cast e
  have l : B.s ≤ 168*b := (Nat.le_mul_of_pos_left _ hy).trans loss
  have c := B.dimension
  exact ⟨B,by omega,by omega,price loss upper small few⟩

end QIso.AxisHold

