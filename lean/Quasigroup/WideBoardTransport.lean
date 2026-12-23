import Quasigroup.WideBoardResolve
import Quasigroup.BatchWalkAccess
import Quasigroup.AxisLiftCache

/-! Move the answer along the point projection. The comparison action on the explicit positions can have a kernel. The auxiliary base is kept separate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.WideBoard
open Carry Wiring Equiv Short Schreier Glue KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {α β : Type u} {l : List Axis.{u}} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000
variable [Finite G] (D : Cover G (space l).T) (law : Laws.{u} c)
    [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    {S : List D.joint} (gen : groupOf S = ⊤) (w : NameBoard.Ready n c ε)
    (count : Nat.card α ≤ n+n^2) (room : Carry.volume l ≤ 2*Real.logb 2 n)
    (size : bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
    (mass : xi D.matrices.ker ≤ KnownBoard.allowance n c ε)
    (len : V.length ≤ n+n^2) (few : S.length ≤ 6*costLog n^2)
set_option maxHeartbeats 5100000
variable {X : Type u} [MulAction G X] [Fintype X] {Z : Type v}
    (f h : X → Z) (bs : Nat.card X ≤ NameBoard.limit n ε)
    (extra : ℕ) (paid : (extra:ℝ) ≤ ((6*costLog n^2:ℕ):ℝ)*fee n c ε)

include w in
theorem le_budget : KnownBoard.cost n c ε ≤ NameBoard.budget n c ε := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold KnownBoard.coefficient
  linarith [exponent_ge w.core.toWindow]

def transport : NameBoard.Response (fun g : G => ∀ x, f x = h (g • x)) n c ε := by
  letI : MulAction D.joint X := MulAction.compHom X D.point
  let W := Board.number f h D.joint
  let q := KnownBoard.tour D law V ok S gen
  let a := resolve D law V ok w count room size mass W bs q (extra + NormalGate.bill D V S)
    (package D law V ok gen w count room mass len few extra paid)
  refine ⟨Sims.push D.point a.state,a.costSoFar,?_,a.compact.push D.point,
    a.bounded.trans (le_budget w)⟩
  apply projected D.point D.onto
  intro g
  exact (Board.equal f h g).symm.trans (a.exactSet g)

def prepared (t : AxisLift.Prepared G l n c ε) :
    NameBoard.Response (fun g : G => ∀ x, f x = h (g • x)) n c ε :=
  let s := t.joint
  transport s.cover law V ok s.generate w count room s.order s.mass len
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (s.short.trans (group_order s.cover w.core.big s.order))) f h bs t.extra t.bound

end QIso.WideBoard

