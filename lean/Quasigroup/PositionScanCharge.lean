import Quasigroup.PositionScanBoard
import Quasigroup.TerminalScanMeasured
import Quasigroup.ExplicitPositionBound

/-! For one mask, share both the flag tree and the restricted matrix coset between output and charge. Count the request, the flag nodes and the matrix restriction calls. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open TerminalScan Shifts Short VectorModel Separation FlagScan VectorChain
open Carry Wiring ExplicitPosition
universe u v
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 1200000
variable {C R : Type u} [Group C] [Group R] {I : Type u} {X : I → Axis.{u}}
    {a h d : ℕ}

open scoped Classical
open Schreier Glue
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
variable {V : Type u} [MulAction C V] [Fintype I] (M : Model C V X a)
    (b : Budget X a d) (D : Model.Supply M b ℕ) (S : List C)
    (f g : V → Option ℕ)

def rate (d : ℕ) := 1 + ⌊(2:ℝ)^(24*(d:ℝ)^((2:ℝ)-FlagRun.σ))⌋₊

def record : State C × ℕ :=
  let P := M.build 1 S f g b
  let tree := P.tree (D.data S f g) (FlagRun.start X)
  let t := Soluble.shrink (Wiring.member X) (Stack.combine tree)
  let z := MatrixMeet.joined X D.solve (start (S.map M.rep)) (Records.shift (M.rep 1)⁻¹ t)
  let a := Soluble.shrink (Wiring.member X) (Sims.push (MonoidHom.fst _ _) z.1)
  let w := (MatrixMeet.back X M.rep S).pull a
  (Records.shift 1 (Records.shift 1 w),1+(tree.nodes+z.2))

theorem colors : (record M b D S f g).1 = D.colors S f g := rfl

theorem price : (record M b D S f g).2 ≤ rate d :=
  Nat.add_le_add_left
    (Nat.le_floor (M.combined 1 S f g D.solve _ (D.data S f g) b)) 1

end QIso.PositionScan

