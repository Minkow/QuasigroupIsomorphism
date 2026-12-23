import Quasigroup.ResidualScanCalls
import Quasigroup.PositionScanReserve
import Quasigroup.PositionScanExtended

/-! Recompute only the residual quotient when the layer's live subgroup becomes known. Use the old prime modules, representation bound and size bound. Restrict subsequent digit tests by intersection. -/
noncomputable section
set_option autoImplicit false
namespace QIso.ResidualScan
open TerminalScan VectorChain VectorModel Short Shifts PrimeCuts PositionScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
open FlagScan Finest SmallMove
universe u v
variable {G : Type u} [Group G] [Finite G] {Y : Type v} [MulAction G Y]
    [DecidableEq Y] [Finite Y] {I : Type u} [Fintype I]
    {d z L B H c : ℕ} {Z : KernelScan.Output G} {U : List Y} {T : Stage G}
    (D : I → Input G) (A : ∀ i, Deck (D i).V) (O : Deck I)
    (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (vol : PrimeCuts.volume D ≤ 2^(L*d))
    (distinct : Function.Injective (fun i => (D i).p)) (old : IsSolvable (start D))
    (i : Instance c d z L B H Z U T)
set_option maxHeartbeats 2090000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192

abbrev Methods (d z L B H : ℕ) (T : Stage G) :=
  Hard D d z L (2^(H*d)) (B*d^2) (footprint G (2^(H*d)) (recursion L B z) T.board.degree)

variable (data : i.Data) (q : Methods D d z L B H T)

def program : PositionScan.Receipt G :=
  i.inspect data (policy D A O r law vol i.params distinct old i.mass U i.base i.deg Z.cut.J q)

theorem accounted (size : Factors.PrimitiveSize.{u}) :
    let o := program D A O r law vol distinct old i data q
    (Schreier.reply o.answer).Correct T.board.Match ∧
    (o.answer = none ↔ ¬∃ g, T.board.Match g) ∧
    (∀ g M, o.answer = some (g,M) → M.length ≤ B*d^2) ∧
    o.allowance (2^(2*L*d^2/z)) ≤ 2^(PositionScan.exponent L c d z+2*L*d^2/z+1) :=
  i.reserve data (policy D A O r law vol i.params distinct old i.mass U i.base i.deg Z.cut.J q) size law

end QIso.ResidualScan

