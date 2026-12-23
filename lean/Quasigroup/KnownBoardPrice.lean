import Quasigroup.KnownBoardSurcharge

/-! At the table scale, the index of the one soluble restriction already fits the common exponent with coefficient one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Geometry Filter
variable {x y q : ℝ}

def allowance (n c : ℕ) (ε : ℝ) :=
  factor c * (tableZ n ε:ℝ)^3 * (Real.logb 2 n * Real.sqrt (Real.logb 2 n))

theorem allowance_eq (n c : ℕ) (ε : ℝ) :
    allowance n c ε = 5 * tableConstant (c:ℝ) * Real.sqrt ((tableZ n ε ^ 6 : ℕ) : ℝ) *
      (Real.logb 2 n * Real.sqrt (Real.logb 2 n)) := by
  rw [Nat.cast_pow,show (tableZ n ε:ℝ)^6 = ((tableZ n ε:ℝ)^3)^2 by ring,
    Real.sqrt_sq (by positivity)]
  rfl

variable (w : Room n c ε)
include w

theorem price (hx : 0 ≤ x) (m : x ≤ allowance n c ε) : surcharge x ≤ exponent n ε := by
  have p := Entropy.Window.lg_ge w.big
  have h : 0 < Real.logb 2 n := by linarith
  have v : x ≤ (tableZ n ε:ℝ)^4 * (Real.logb 2 n * Real.sqrt (Real.logb 2 n)) := by
    refine m.trans ?_
    unfold allowance
    rw [pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w.ample (by positivity))
      (by positivity)
  have r := pay w.large w.ready.fit w.logs hx v
  have nn : 0 ≤ surcharge x := mul_nonneg hx (add_nonneg (by norm_num)
    (Real.logb_nonneg (by norm_num) (by linarith)))
  rw [exponent,Real.rpow_sub h,Real.rpow_two,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left w.raised nn).trans r

theorem branches [Finite G] (D : Cover G (space l).T) (law : Laws.{u} c)
    (m : xi D.matrices.ker ≤ allowance n c ε) :
    ((subgroup D law).index:ℝ) ≤ (2:ℝ)^(exponent n ε) :=
  (Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr (show 0 < (subgroup D law).index by rw [Subgroup.index_eq_card]; exact Nat.card_pos))).mp
    ((index D law).trans (price w (xi_nonneg _) m))

end QIso.KnownBoard

