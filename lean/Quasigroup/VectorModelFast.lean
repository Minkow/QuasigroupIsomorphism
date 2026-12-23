import Quasigroup.VectorModelSolve
import Quasigroup.VectorModelSweep

/-! Run the entire single-layer comparison with shared row transport. The list answer is literally identical to the unshared computation. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type u} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 780000

variable {K : Type} {D : K → Type} [∀ k, AddCommGroup (D k)] [∀ k, DecidableEq (D k)]
    (c : Certified n B S) (φ : ∀ k, ZMod n →+ D k) (O : Deck K) (U : ∀ k, Deck (D k))
    (f h : X → Z)

open Glue Schreier
variable [(groupOf S).Normal] [Fintype K] (split : Nonempty (Split φ))
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {m : ℕ} (width : Small ⊤ (groupOf S) m)

def inspect (g : G) (a : (run c φ O U f h).board.X → (run c φ O U f h).board.X → Bool) :=
  sweep (PhaseScan.positions n B S) (device c) φ g (run c φ O U f h).order.entries a

omit [(groupOf S).Normal] [Fintype K] in
theorem inspect_eq (g : G) (a : (run c φ O U f h).board.X → (run c φ O U f h).board.X → Bool) :
    inspect c φ O U f h g a =
      (run c φ O U f h).order.entries.all (fun y => a y (g • y)) :=
  sweep_eq _ _ _ _ _ _

def compare : ((run c φ O U f h).board.X → ℕ) → G → Bool :=
  let W := run c φ O U f h
  let F := W.board.source
  let L := W.order.entries
  fun b g => sweep (PhaseScan.positions n B S) (device c) φ g L
    fun x y => decide (F x = b y)

omit [(groupOf S).Normal] [Fintype K] in
theorem compare_eq : compare c φ O U f h = (run c φ O U f h).equal := by
  funext b g
  exact inspect_eq _ _ _ _ _ _ _ _

def fast {T : List G} (gen : groupOf T = ⊤) : State G :=
  let answer := (run c φ O U f h).via (fixed c φ O U f h) width gen ok
    (compare c φ O U f h) (compare_eq c φ O U f h)
  (restore c φ O U f h split ok (reference c φ f h split ok width) answer).val

theorem fast_eq {T : List G} (gen : groupOf T = ⊤) :
    fast c φ O U f h split ok width gen = solve c φ O U f h split ok width gen := by
  unfold fast solve
  rw [Stage.via_eq]

end QIso.VectorModel

