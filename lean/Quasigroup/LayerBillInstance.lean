import Quasigroup.LayerBillPolicy
import Quasigroup.CallCostInstance

/-! The slot estimate is required only at a matched prime. The original instance supplies all other bounds for the replay. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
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


set_option maxHeartbeats 6890000
set_option synthInstance.maxHeartbeats 370000

def methodFee :
    ReadHard D (d := d) (z := z) (L := L) (m := 2^(H*d)) (B := B)
      (N := footprint G (2^(H*d)) (recursion L B z) T.board.degree)
      (chargeMethod D facts vol i large) (2^(22*units (L*d))) := by
  let n := capacity d L H
  have a : 0 < n := by unfold n capacity; omega
  have b : 4*(L*d) ≤ n := by unfold n capacity; omega
  have w := linear (positive i.params)
  have y := (positive i.params).trans_le w
  have t := i.limit.trans (Nat.pow_le_pow_right (by decide) (height_control i.params i.win))
  have x := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 28 w)
  intro K _ _ f inj
  exact LayerBill.hard D i.params large i.base
    (i.deg.trans (Nat.pow_le_pow_right (by decide) (by unfold n capacity; omega))) vol facts
    (supply D i.params large a b) y t (field i) x (fun _ k => MatrixCost.matched i.params i.win k) f inj

def perDigit :
    PerDigit (trackPolicy D A O r facts vol distinct old i large) (2^(22*units (L*d))) := by
  have w := linear (positive i.params)
  have y := (positive i.params).trans_le w
  have t := i.limit.trans (Nat.pow_le_pow_right (by decide) (height_control i.params i.win))
  exact policyFee D A O r facts.primitive vol i.params distinct old i.mass U i.base i.deg
    Z.cut.J (methods D facts vol i large) y t (field i) (chargeMethod D facts vol i large)
    (methodFee D facts vol i large)


end QIso.LayerBill

