import Quasigroup.VectorModelLive
import Quasigroup.ReturnCapRecover

/-! Run the backward pass on the actual answer subgroup using the computed live deck and the original position count as the coordinate cap. -/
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

abbrev Solver (c : Certified n B S) (φ : ∀ k, ZMod n →+ D k) (f h : X → Z) :=
  (device c).Solver φ (paint n B S f) (paint n B S h)

variable [(groupOf S).Normal] [Fintype K] (split : Nonempty (Split φ))
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

def restore (solver : Solver c φ f h) (s : (run c φ O U f h).board.Answer) :
    {w : State G // (reply w).Correct ((device c).Exact (paint n B S f) (paint n B S h))} :=
  ReturnCap.recover (layer c.image) (key c) (b := Fintype.card X) Nat.card_eq_fintype_card.le
    (live n B S f).all (internal_all S) ok split solver s.val
    (fun g => (run_iff c φ O U f h g).symm.trans (s.property g))

variable {A : Type w} [AddCommGroup A] [AddAction A X] [Finite A] [Module (ZMod n) A]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S))
include r in
theorem returned (solver : Solver c φ f h) (s : (run c φ O U f h).board.Answer) :
    (reply (restore c φ O U f h split ok solver s).val).Correct
      (fun g => ∀ x, f x = h (g • x)) :=
  fun g => (reads r c f h g).symm.trans ((restore c φ O U f h split ok solver s).property g)

end QIso.VectorModel

