import Quasigroup.CallCostRecord
import Quasigroup.AxisStepsReturn

/-! Take the counter from the very mixed solve supplying the answer. The terminal case adds one unit to the number of matrix solves. A failed quotient skips its invariant child. -/
noncomputable section
set_option autoImplicit false
namespace QIso.CallCost
open AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup Mixed
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {H K : Subgroup G} {p N : ℕ}
set_option maxHeartbeats 980000

namespace PairTask
variable (r : Pair H K) (A : Actions H K V p N)

variable {Y : Type w} [MulAction G Y] {U : List Y} {m : ℕ}
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
set_option synthInstance.maxHeartbeats 171000
set_option synthInstance.maxSize 8192

variable [Finite G] [Finite V] [Finite Y] [DecidableEq Y] [IsSolvable K]
    (oracle : MatrixSolver.{u,v,u} H V)

def task {b : ℕ} (room : budget N (width V) ≤ b) : Task G V b := by
  intro S P w
  let t := r.answer S A base deg oracle P w
  exact (listReply t.reply.val t.reply.property,⟨t.calls,Nat.lt_succ_of_le (t.within.trans room)⟩)

theorem value {b : ℕ} (room : budget N (width V) ≤ b) :
    erase (task r A base deg oracle room) = r.solver A base deg oracle := rfl

theorem cost {b : ℕ} (room : budget N (width V) ≤ b)
    (S : List G) (P : Patch (groupOf S) V) (w : V) :
    (task r A base deg oracle room S P w).2.val =
      (r.answer S A base deg oracle P w).calls := rfl

end PairTask

end QIso.CallCost

