import Quasigroup.RootScanPlanner
import Quasigroup.RowScanEntry

/-! Compute the joint restriction from the presentations alone. The primitive classification hypothesis is erased. No caller-supplied form, chart, type tag or subgroup reader is used. -/
set_option autoImplicit false
namespace QIso.RootScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable (r : Room c L d z) (law : PrimitiveInput.{u} c)
variable {I : Type u} [Fintype I] (D : I → Input G) (A : ∀ i, Deck (D i).V)
    (S : List G) (gen : groupOf S = ⊤) (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (order : List I)
open Isolation
universe v
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y) (m : ℕ)

def compute (d z L : ℕ) (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d)) :=
  RowScan.jointKeys planner D A S gen order U m d z L r law mass

include r law gen mass
theorem computed [Finite Y] (base : Sims.Base (⊤ : Subgroup G) U)
    (deg : Nat.card Y ≤ m) (all : ∀ i, i ∈ order) :
    let n := 2^(2*L*d^2/z)
    let R := compute D A S gen order U m d z L r law mass
    ∃ E : ∀ i, (D i).Answer (rankCut d z),
      (∀ i, groupOf (RowScan.lists planner D A S gen d z r law mass i) = (E i).cut.domain) ∧
      Complete (joint (projections D E)) n R ∧ R.1.length ≤ (joint (projections D E)).index :=
  RowScan.joint_exact planner r law D A S gen mass order U m base deg all

end QIso.RootScan

