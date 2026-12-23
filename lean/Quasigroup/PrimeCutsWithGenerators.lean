import Quasigroup.PrimeCutsSource
import Quasigroup.PrimeCutsFileCost

/-! One program works for every supplied family of generators of its cuts. The lists are obtained from the original action, a base, local bases, and the a priori branch budget. Construction of the local cuts is a distinct obligation. -/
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

variable {H : ℕ} (base : Sims.Base (⊤ : Subgroup G) V)
  (deg : Nat.card Y ≤ 2^(H*d)) (gen : groupOf M = ⊤) (boardSize : T.degree ≤ 2^(H*d))
  (distinct : Function.Injective (fun i => (D i).p))
  (sol : IsSolvable (start D)) (size : Nat.card G ≤ 2^(A*d^2))
  (vol : volume D ≤ 2^(L*d)) (win : Space d z L A (scale L H))

include P base deg gen boardSize distinct sol size vol win

theorem with_generators (law : PrimitiveInput.{u} c) :
    ∃ (E : ∀ i, (D i).Answer (rankCut d z))
      (U : Program D E T V (trimList V (2^(H*d)) M) (2^(H*d))
        (L := L) (A := A) (scale L H) (Nat.card G).primeFactors),
      Tested D E T V (trimList V (2^(H*d)) M) (2^(H*d)) (Nat.card G).primeFactors U ∧
      (trimList V (2^(H*d)) M).length ≤ A*d^2 ∧
      ∀ [∀ i, DecidableEq (D i).V] (order : List I) (S : ∀ i, List (D i).X)
        (b : ∀ i, (D i).Basis), (∀ i, i ∈ order) →
        (∀ i, groupOf (S i) = (E i).cut.domain) →
        let n := 2^(2*L*d^2/z)
        let F := compile D order (basisData D b) S
        let keys := trimList V (2^(H*d)) M
        fetch D order (basisData D b) S V (2^(H*d)) M n = U.split.lists ∧
        trialCost (ask D F) keys n ≤ (n+1)*(2*(A*d^2)*n*n) ∧
        (raw (ask D F) keys (tour (ask D F) keys n)).length ≤ 2*(A*d^2)*n := by
  obtain ⟨E⟩ := supply vol law ((by decide : 19 ≤ 43).trans P.high) P.fit
  obtain ⟨U,tested,short⟩ := on_lists D P E T V M vol base deg gen boardSize distinct sol size win
  refine ⟨E,U,tested,short,?_⟩
  intro inst order S b all localGen
  exact ⟨matches_run D P E T V M _ order S b all localGen vol _ U,
    scan_calls D P E T V M _ order S b all localGen vol _ U size⟩

end QIso.PrimeCuts

