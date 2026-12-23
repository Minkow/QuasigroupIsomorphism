import Quasigroup.PrimeCutsReadout
import Quasigroup.PrimeCutsDirect
import Quasigroup.PrimeCutsPrimeList

/-! Programs from supplied generators and a faithful action base. The source list is sifted directly. There is no conversion of the ambient group to a list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

variable {d z L A : ℕ}

open Carry Wiring ExplicitPosition
variable {k h W : ℕ}

variable (P : Parameters c d z L A) (R : Space d z L A W)
  (E : ∀ i, (D i).Answer (rankCut d z))

open Short Schreier Glue Shifts Wiring.Copies
variable [Finite G] {Y : Type v} [MulAction G Y] [Finite Y] [DecidableEq Y]
  (T : Board G) (V : List Y) (M : List G) (m : ℕ)
  [∀ i, DecidableEq (D i).V] (order : List I) (S : ∀ i, List (D i).X)
  (b : ∀ i, (D i).Basis)
  (all : ∀ i, i ∈ order) (localGen : ∀ i, groupOf (S i) = (E i).cut.domain)
  (vol : volume D ≤ 2^(L*d)) (Q : Finset ℕ)

variable {H : ℕ} (base : Sims.Base (⊤ : Subgroup G) V)
    (deg : Nat.card Y ≤ 2^(H*d)) (gen : groupOf M = ⊤) (boardSize : T.degree ≤ 2^(H*d))
    (distinct : Function.Injective (fun i => (D i).p))
    (sol : IsSolvable (start D)) (size : Nat.card G ≤ 2^(A*d^2))

omit [∀ i, DecidableEq (D i).V] in
include P base deg gen boardSize distinct sol size vol in
theorem on_lists (win : Space d z L A (scale L H)) :
    ∃ U : Program D E T V (trimList V (2^(H*d)) M) (2^(H*d))
      (L := L) (A := A) (scale L H) (Nat.card G).primeFactors,
      Tested D E T V (trimList V (2^(H*d)) M) (2^(H*d)) (Nat.card G).primeFactors U ∧
      (trimList V (2^(H*d)) M).length ≤ A*d^2 := by
  obtain ⟨_,g,n⟩ := consistent V _ M base deg gen size
  have capG : Cap (Nat.card G).primeFactors (2^(H*d)) :=
    ⟨fun _ h => (Nat.mem_primeFactors.mp h).1,Nat.pow_pos (by decide)⟩
  have f := feasible E vol distinct sol size P.order P.high P.separation P.ratio
  obtain ⟨U⟩ := program D P win E T V _ _ vol base deg g capG
    (order_weight P size T boardSize) f
  exact ⟨U,tested D P E T V _ _ _ vol U,n⟩

end QIso.PrimeCuts

