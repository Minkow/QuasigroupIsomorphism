import Quasigroup.VectorChainFootprint

/-! A single executable reference comparison starting at the prime actions. The general structural hypotheses of the separation step are explicit parameters. The final orbit routine need not be efficient. -/
set_option autoImplicit false
namespace QIso.VectorChain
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
variable (pos : 0 < m) (W : Stage G)

include P distinct sol size in
theorem input_ready :
    Ready (KernelScan.solve D A S gen O U m d z L B r law mass base deg)
      (B*d^2) (2^(2*L*d^2/z)) (recursion L B z) := by
  obtain ⟨_,k,index,_,_,_,v,h⟩ :=
    KernelScan.solved r law D A S gen mass O U m base deg P distinct sol size
  exact prepared k index v h

def fromInputs : Schreier.State G :=
  execute deg base pos (input_ready r law D A S gen mass O U m base deg P distinct sol size) W

theorem input_correct :
    let s := fromInputs r law D A S gen mass O U m base deg P distinct sol size pos W
    (Schreier.reply s).Correct W.board.Match ∧
    ∀ x T, s = some (x,T) → T.length ≤ B*d^2 := by
  let h := input_ready r law D A S gen mass O U m base deg P distinct sol size
  exact ⟨correct deg base pos h W,fun x T e =>
    output deg base h.split W (fallback deg base pos h W) size e⟩

end QIso.VectorChain

