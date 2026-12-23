import Quasigroup.MatrixCostSuite
import Quasigroup.CallCostPair

/-! The pullback along the displayed pair and the final map of the coset to the source change no matrix invocation. -/
noncomputable section
set_option autoImplicit false
namespace QIso.MatrixCost
open AxisSteps CallCost
open Gluing Tensor Short Schreier Glue Subgroup Mixed
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {H K : Subgroup G} {p N : ℕ}
set_option maxHeartbeats 980000

variable (r : Pair H K) (S : List G) (A : Actions H K V p N)

variable {Y : Type w} [MulAction G Y] {U : List Y} {m : ℕ}
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
set_option synthInstance.maxHeartbeats 171000
set_option synthInstance.maxSize 8192

variable [Finite G] [Finite V] [Finite Y] [DecidableEq Y] [IsSolvable K]
    [Fact p.Prime] {oracle : MatrixSolver.{u,v,u} H V} {b : ℕ} (z : Charge oracle b)

def pair (P : Patch (groupOf S) V) (w : V) :
    Bill (r.answer S A base deg oracle P w).calls b := by
  letI := r.motion S V
  exact replay A z _ (r.input S base deg) (r.maps S A) (r.lifted S P) w

def bill {l : ℕ} (room : budget N (width V) ≤ l) (P : Patch (groupOf S) V) (w : V) :
    Bill (PairTask.task r A base deg oracle room S P w).2.val b :=
  pair r S A base deg z P w

end QIso.MatrixCost

