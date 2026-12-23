import Quasigroup.AxisPlanSupply
import Quasigroup.ResidualScanUse

/-! Use the supplied geometric method for every new residual subgroup in the position comparison. A complete point list suffices for sifting. Its length stays outside the dimension parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisPlan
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

def capacity (d L H : ℕ) := max (4*(L*d)) (max (H*d) 1)

def methods : ResidualScan.Methods D d z L B H T := by
  let n := capacity d L H
  intro K _ _ f inj
  exact hard D i.params large (r := n) (by unfold n capacity; omega)
    (by unfold n capacity; omega) i.base
    (i.deg.trans (Nat.pow_le_pow_right (by decide) (by unfold n capacity; omega))) vol facts f inj

def receipt : PositionScan.Receipt G :=
  ResidualScan.program D A O r facts.primitive vol distinct old i data
    (methods D facts vol i large)

theorem charged (size : Factors.PrimitiveSize.{u}) :
    let o := receipt D A O r facts vol distinct old i data large
    (Schreier.reply o.answer).Correct T.board.Match ∧
    (o.answer = none ↔ ¬∃ g, T.board.Match g) ∧
    (∀ g M, o.answer = some (g,M) → M.length ≤ B*d^2) ∧
    o.allowance (2^(2*L*d^2/z)) ≤ 2^(PositionScan.exponent L c d z+2*L*d^2/z+1) :=
  ResidualScan.accounted D A O r facts.primitive vol distinct old i data
    (methods D facts vol i large) size

end QIso.AxisPlan

