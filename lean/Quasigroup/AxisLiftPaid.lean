import Quasigroup.AxisLiftInvoice

/-! Charge the auxiliary lift requests and the full comparison together, under one allowance for a single visible position request. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
variable [Finite G] (D : Cover G (space l).T) (law : Laws.{u} c)
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16800
open Isolation
variable [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    {S : List D.joint} (gen : groupOf S = ⊤)
    (win : Window n c ε) (count : Nat.card α ≤ n)
    (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    (size : bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
    (W : Board D.joint) (bs : W.degree ≤ (n+n^2)^2)
set_option maxHeartbeats 4700000

variable (w : Room n c ε) (mass : xi D.matrices.ker ≤ allowance n c ε)
    (extra : ℕ) (paid : (extra:ℝ) ≤ (((6*costLog n^2:ℕ):ℝ)+1)*fee n c ε)

include mass paid in
theorem prepaid :
    ((extra + spent D law V ok gen w.toWindow count room size W bs : ℕ) : ℝ) ≤ cost n c ε := by
  let q := tour D law V ok S gen
  let f := fun r => branch D law V ok gen w.toWindow count room size W bs r
  have h : (q.reps.length : ℝ) ≤ (2:ℝ)^KnownBoard.exponent n ε :=
    (Nat.cast_le.mpr q.few).trans (branches w D law mass)
  have y := sum_cost q.reps (fun r => (f r).weight) (fun r => (f r).paid)
  rw [Nat.cast_add,spent,Nat.cast_add,Nat.cast_one]
  exact (add_le_add paid (add_le_add le_rfl
    (y.trans (mul_le_mul_of_nonneg_right h (by unfold fee; positivity))))).trans (invoice w)

end QIso.AxisLift

