import Quasigroup.KnownBoardOutput
import Quasigroup.AxisLiftPaid
import Quasigroup.NormalGateBoard

/-! Use the action on the positions through the point projection. Only the separate sifting action on the auxiliary disjoint union has to be faithful. -/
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
variable [Finite G] (D : Cover G (space l).T) (law : Laws.{u} c)
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16800
open Isolation
variable [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    {S : List D.joint} (gen : groupOf S = ⊤)
    (w : Room n c ε) (count : Nat.card α ≤ n)
    (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    (size : bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
    (mass : xi D.matrices.ker ≤ allowance n c ε)
    {X : Type u} [MulAction G X] [Fintype X] {Z : Type v}
    (f h : X → Z) (bs : Nat.card X ≤ (n+n^2)^2)
    (len : V.length ≤ n) (few : S.length ≤ 6*costLog n^2)
    (extra : ℕ) (paid : (extra:ℝ) ≤ ((6*costLog n^2:ℕ):ℝ)*fee n c ε)
set_option maxHeartbeats 4900000

def transport : Output (fun g : G => ∀ x, f x = h (g • x)) n c ε := by
  letI : MulAction D.joint X := MulAction.compHom X D.point
  let W := Board.number f h D.joint
  let a := resolve D law V ok gen w.toWindow count room size W bs
  refine ⟨Sims.push D.point a.val,extra + NormalGate.bill D V S +
    spent D law V ok gen w.toWindow count room size W bs,?_,?_,
    AxisLift.prepaid D law V ok gen count room size W bs w mass (extra + NormalGate.bill D V S)
      (NormalGate.package w D law V ok S gen count room mass len few extra paid)⟩
  · apply projected D.point D.onto
    intro g
    exact (Board.equal f h g).symm.trans (a.property g)
  exact Compact.push (s := a.val)
    (fun _ _ output => short_output D law V ok gen w.toWindow count room size W bs output) D.point

end QIso.KnownBoard

