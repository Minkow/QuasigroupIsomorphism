import Quasigroup.VectorModelTerminal
import Quasigroup.VectorModelRestore
import Quasigroup.ReturnCapReference

/-! A fully executable single-layer comparison with a bounded-index solver. The index bound is a separate parameter. Large-index calls require an independent efficiency analysis. -/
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

def reference : Solver c φ f h :=
  ReturnCap.reference (layer c.image) (key c) (b := Fintype.card X) Nat.card_eq_fintype_card.le
    (live n B S f).all (internal_all S) ok split width

def solve {T : List G} (gen : groupOf T = ⊤) : State G :=
  let answer := (run c φ O U f h).finish (fixed c φ O U f h) width gen ok
  (restore c φ O U f h split ok (reference c φ f h split ok width) answer).val

variable {A : Type w} [AddCommGroup A] [AddAction A X] [Finite A] [Module (ZMod n) A]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S))
include r in
theorem solved {T : List G} (gen : groupOf T = ⊤) :
    (reply (solve c φ O U f h split ok width gen)).Correct
      (fun g => ∀ x, f x = h (g • x)) :=
  returned c φ O U f h split ok r (reference c φ f h split ok width)
    ((run c φ O U f h).finish (fixed c φ O U f h) width gen ok)

end QIso.VectorModel

