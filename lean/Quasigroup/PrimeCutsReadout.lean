import Quasigroup.PrimeCutsFetch
import Quasigroup.PrimeCutsDefault

/-! At the explicit branch bound the ordinary lists from the compiled scan coincide with the representative and generator lists of every compatible transport run. -/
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

variable (U : Program D E T V (trimList V m M) m (L := L) (A := A) W Q)
include P all localGen vol

theorem matches_run :
    fetch D order (basisData D b) S V m M (2^(2*L*d^2/z)) = U.split.lists :=
  U.explicit_lists (answer D order S E b all localGen) (branches_bound D P E vol)

include U in
theorem scan_calls (size : Nat.card G ≤ 2^(A*d^2)) :
    let n := 2^(2*L*d^2/z)
    let test := ask D (compile D order (basisData D b) S)
    let keys := trimList V m M
    trialCost test keys n ≤ (n+1)*(2*(A*d^2)*n*n) ∧
    (raw test keys (tour test keys n)).length ≤ 2*(A*d^2)*n := by
  obtain ⟨a,r⟩ := U.explicit_cost (answer D order S E b all localGen)
    (branches_bound D P E vol)
  have h : (trimList V m M).length ≤ A*d^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Short.short (Sims.decides U.degree U.base) M).trans
      ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans size)
  exact ⟨a.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 h)))),r.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h))⟩

end QIso.PrimeCuts

