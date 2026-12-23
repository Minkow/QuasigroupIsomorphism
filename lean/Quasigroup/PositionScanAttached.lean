import Quasigroup.PositionScanTransfer
import Quasigroup.KernelScanAttached
import Quasigroup.TerminalScanInputs

/-! Use the same output and witnesses that certified the projection. In particular, the action on the true range is faithful, with the budget for the actual prime blocks. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open TerminalScan
open VectorChain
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
    (O : Deck I)
open Isolation
open RootScan
universe v
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (U : List Y) (m : ℕ)
variable [Finite Y] (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
open QuotientScan Separation VectorModel
variable {B : ℕ} (P : Parameters c d z L B)
    (distinct : Function.Injective (fun i => (D i).p))
    (sol : IsSolvable (start D)) (size : Nat.card G ≤ 2^(B*d^2))
variable {H : ℕ} (win : Space d z L B (scale L H)) (W : Stage G)

open ExplicitPosition
variable (degG : Nat.card Y ≤ 2^(H*d)) (bs : W.board.degree ≤ 2^(H*d))

include P distinct sol size win bs in
theorem attached :
    let Z := KernelScan.solve D A S gen O U (2^(H*d)) d z L B r law mass base degG
    Nonempty (Charts Z.cut.data.view.range (2^(height L B (scale L H) d z))
      (L*d) (arity (slope L B (scale L H) z))) := by
  obtain ⟨E,F,_,_,_,_,_,_,_,⟨e,_⟩,_⟩ :=
    KernelScan.attached r law D A S gen mass O U base P distinct sol size W.board degG bs win
  exact ⟨{ I := PrimeCuts.rows D E, axes := PrimeCuts.axes D E, atlas := transfer F.model e, price := F.budget }⟩

end QIso.PositionScan

