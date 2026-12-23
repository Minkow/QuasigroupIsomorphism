import Quasigroup.PrimeCutsReadout
import Quasigroup.PrimeCutsCensus

/-! The same cap used in the structural theorem suffices for the cached implementation. The actual joint index, not the product bound, can be used in its read count. -/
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

theorem metered {t : ℕ} (size : Nat.card G ≤ 2^(A*d^2)) (unique : order.Nodup)
    (len : ∀ i, (S i).length ≤ t) :
    let points := basisData D b
    let r := (joint (projections D E)).index
    let n := 2^(2*L*d^2/z)
    r ≤ n ∧ fast D order points S V m M n = U.split.lists ∧
    census D order points S V m M n ≤ readBudget (L*d) (A*d^2) t V.length m M.length r := by
  have h : (joint (projections D E)).index ≤ 2^(2*L*d^2/z) :=
    U.localData.result.cost.trans (branches_bound D P E vol)
  have gen : groupOf M = ⊤ := (Short.generates (Sims.decides U.degree U.base) M).symm.trans
    U.generators
  exact ⟨h,(fast_eq D order S V m M b _).trans
    (matches_run D P E T V M m order S b all localGen vol Q U),
    (counted b S vol all unique V m M U.base U.degree gen size E localGen len le_rfl h).2.2.2.2⟩

end QIso.PrimeCuts

