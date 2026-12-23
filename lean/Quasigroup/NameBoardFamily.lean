import Quasigroup.NameBoardSearch

/-! Unrooted transport of a family of distinct subsets. Repetitions in either list are harmless. All limits are taken at the original table size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000
open Factors AxisLift
variable {l : List Axis.{u}}
variable [Finite G] (a : Model G l n) (w : Ready n c ε) (law : Laws.{u} c)
variable {X : Type u} [MulAction G X]
open scoped Pointwise
variable [Fintype X] [DecidableEq X] (cap : Nat.card X ≤ limit n ε)
    (A B : List (Finset X)) (r : G) (S : List G)

def run : Ledger G n c ε :=
  (tests a w law cap).solve A B (2^(cut n ε*costLog n)) r S (6*costLog n/cut n ε)

def calls (n : ℕ) (ε : ℝ) := 2^(costLog n*costLog n/tableZ n ε)

variable (left : A.length ≤ 2^(2*costLog n)) (right : B.length ≤ 2^(2*costLog n))
include left right

theorem family :
    let R := run a w law cap A B r S
    (reply R.run.answer).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ Records.Maps A.toFinset B.toFinset g) ∧
    R.run.nodes + R.run.comparisons ≤ calls n ε ∧
    R.run.leaves ≤ 2^(costLog n*costLog n/(100*tableZ n ε)) := by
  have h : 0 < tableZ n ε := lt_of_lt_of_le (by decide) w.many
  simp only [run,Tests.solve_run]
  exact Records.reduction (tests a w law cap).erase A B r S
    (a := 6) (b := 2) (k := cut n ε) h (by unfold cut; norm_num) w.spread
    ((a.restrict (groupOf S)).order w) left right (NameBoard.exact a w law cap)

end QIso.NameBoard

