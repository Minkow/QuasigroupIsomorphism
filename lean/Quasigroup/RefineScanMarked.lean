import Quasigroup.RefineScanSeed
import Quasigroup.RefineScanMoved
import Quasigroup.WittDifference

/-! On marked input the computed table is the true quadratic refinement at the same scale as the recovered pairing. A later fallback makes no use of its values on unmarked input. -/
set_option autoImplicit false
namespace QIso.RefineScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,u,u} p} {N : Subgroup Q.Marginal}
    (T : Realization N)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
open Clifford.Embedded Trim
variable (S : List N) (gen : groupOf S = ⊤) (D : CyclicField.Data N Q.X)
    (M : CyclicField.Data.Model D T.E.U T.K T.E.act) (P : T.Split)
open Subgroup
variable (O : Polar.Model T.K T.E.U)
    (h : (T.E.aut T.overK).range = ⁅isometries O,isometries O⁆)
    (B : FormScan.Table D.V) (c : T.K)
    (matchB : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y)))

def refineTable {G : Type u} [Group G] {X : Type v} [AddCommGroup X]
    [DistribMulAction G X] (S : List G) (D : CyclicField.Data G X)
    (B : FormScan.Table D.V) : Values D.V :=
  letI := D.table.dec
  compute S D.table B D.unit

include gen M P h matchB
theorem marked (r : 2 ≤ T.rank) (t : O.marked = true) :
    (refineTable S D B).get = fun x => M.code (c * O.q (M.e x)) := by
  letI := D.table.dec
  have m := moved S D.unit (exists_move T S gen D M P r)
  have sp := simple T D M P _ m
  refine compute_eq S D.table B D.unit gen sp _ ?_ ?_ ?_
  · simp only [map_zero,O.origin t,mul_zero]
  · intro g x
    have le : (T.E.aut T.overK).range ≤ isometries O := h.le.trans (commutator_le_self _)
    have f := (le (show T.E.aut T.overK g ∈ (T.E.aut T.overK).range from ⟨g,rfl⟩)).2
    rw [M.equivariant]
    exact congrArg (fun y => M.code (c*y)) (f (M.e x))
  · intro x y
    rw [map_add,(O.extra t).2.2,mul_add,mul_add,map_add,map_add,matchB]

theorem null_iff (r : 2 ≤ T.rank) (t : O.marked = true) (pos : c ≠ 0) (x : D.V) :
    (refineTable S D B).get x = 0 ↔ O.q (M.e x) = 0 := by
  rw [marked T S gen D M P O h B c matchB r t]
  exact (map_eq_zero_iff M.code M.injective).trans (mul_eq_zero_iff_left pos)

end QIso.RefineScan

