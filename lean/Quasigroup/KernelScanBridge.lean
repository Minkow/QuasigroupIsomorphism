import Quasigroup.KernelScanRun
import Quasigroup.PrimeCutsOutcome

/-! Transfer the separating series to the exact projection returned by the program. This step needs neither a color board nor an efficient oracle for the subsequent transport. -/
set_option autoImplicit false
namespace QIso.KernelScan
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
open QuotientScan Separation
variable {B : ℕ} (P : Parameters c d z L B)
    (distinct : Function.Injective (fun i => (D i).p))
    (sol : IsSolvable (start D)) (size : Nat.card G ≤ 2^(B*d^2))

variable (E : ∀ i, (D i).Answer (rankCut d z)) (Z : QuotientScan.Result G)
    (source : Z.J = Isolation.joint (projections D E))
    (same : Z.data.view.ker.map Z.J.subtype = actual D E)
include mass P distinct sol size source same

theorem bridge :
    let t := PrimeCuts.length D E (allowance B z)
    Endpoint Z.data.view.rangeRestrict (B*d^2) t (Nat.card G).primeFactors ∧
    9^t ≤ recursion L B z := by
  have f := feasible E mass distinct sol size P.order P.high P.separation P.ratio
  have small : Nat.card (Isolation.joint (board D E)) < 2^(B*d^2+1) :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt
      (size.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have e := f.localInputs.arrive _ small
  have n := (few E).trans (dimensions mass)
  rw [←flat_order D E] at n
  exact ⟨transfer source Z.data.view (PrimeCuts.map D E) same e,layers P E n⟩

include base deg in
theorem series_bound (image : Nat.card Z.data.X ≤ 2^(L*d)) :
    let R := run U m (2^(L*d)) (B*d^2) Z
    Verified Z R (B*d^2) (PrimeCuts.length D E (allowance B z)) (Nat.card G).primeFactors ∧
    9^R.rows.length ≤ recursion L B z := by
  obtain ⟨v,a⟩ := bridge D mass P distinct sol size E Z source same
  have h := verified U m _ _ Z deg base size image v
  exact ⟨h,(Nat.pow_le_pow_right (by decide) h.height).trans a⟩

end QIso.KernelScan

