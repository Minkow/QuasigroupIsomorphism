import Quasigroup.DigitTraceRows
import Quasigroup.CallCostOrder

/-! The fee list belongs to the same stage receipt. Its length is the counter returned by the original comparison. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DigitTrace
open CallCost
open AxisPlan
open TerminalScan VectorChain VectorModel Short Shifts PrimeCuts PositionScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
open FlagScan Finest SmallMove
universe u v
variable {G : Type u} [Group G] [Finite G] {Y : Type v} [MulAction G Y]
    [DecidableEq Y] [Finite Y] {I : Type u} [Fintype I]
    {d z L B H c : ℕ} {Z : KernelScan.Output G} {U : List Y} {T : Stage G}
    (D : I → Input G) (A : ∀ i, Deck (D i).V) (O : Deck I)
    (r : Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (vol : PrimeCuts.volume D ≤ 2^(L*d))
    (distinct : Function.Injective (fun i => (D i).p)) (old : IsSolvable (start D))
    (i : Instance c d z L B H Z U T) (data : i.Data)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option maxHeartbeats 3530000
set_option synthInstance.maxHeartbeats 295000
set_option synthInstance.maxSize 15300


set_option maxHeartbeats 4820000
set_option synthInstance.maxHeartbeats 370000

def inspect {k : Prices} (pol : PositionScan.Instance.Prime Z d z L B H T) (guide : PricedPolicy pol k) :
    Log (i.inspect data pol).digits k := by
  let tr := batch i.deg i.base (by positivity) i.ac.toReady T i.mass pol
    (terminals i.deg i.base (by positivity) i.ac T i.chart i.limit data) guide
  exact tr.cast (digits_eq i.deg i.base (by positivity) i.ac T i.chart i.limit data i.mass pol).symm

def actual : Log (AxisPlan.receipt D A O r facts vol distinct old i data large).digits
    ⟨ratePerDigit d z L,2^(22*units (L*d))⟩ :=
  inspect i data (selected D A O r facts vol distinct old i large)
    (attachFees (trackPolicy D A O r facts vol distinct old i large)
      (LayerBill.perDigit D A O r facts vol distinct old i large))

def work :=
  let o := AxisPlan.receipt D A O r facts vol distinct old i data large
  o.terminal + o.digits + (actual D A O r facts vol distinct old i data large).fees.sum

theorem charged :
    let o := AxisPlan.receipt D A O r facts vol distinct old i data large
    work D A O r facts vol distinct old i data large ≤ o.allowance (ratePerDigit d z L) := by
  intro o
  exact Nat.add_le_add_left (actual D A O r facts vol distinct old i data large).total _

end QIso.DigitTrace

