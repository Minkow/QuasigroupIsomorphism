import Quasigroup.VectorModelReadKey

/-! A deck of exactly the live rows. Its length and the cap for restoring each equality are bounded by the size of the original position set. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type v} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 780000

def live (n : ℕ) [NeZero n] (B : Deck X) (S : List G) (f : X → Z) :
    Deck (paint n B S f).Open :=
  restrict (PhaseScan.positions n B S) _ (fun a => ((paint n B S f).label a).isSome)
    (fun _ => Iff.rfl)

theorem subtype_bound {I : Type v} (A : Deck I) (p : I → Prop) (D : Deck {i // p i}) :
    D.entries.length ≤ Nat.card I := by
  letI := finite D
  letI := finite A
  rw [Deck.size,←Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun i : {i // p i} => i.val) Subtype.val_injective

theorem live_bound (f : X → Z) :
    (live n B S f).entries.length ≤ Fintype.card X := by
  have u := subtype_bound (PhaseScan.positions n B S) (paint n B S f).live (live n B S f)
  rw [←PhaseScan.num_keys] at u
  exact u.trans (PhaseScan.total_le (n := n) (B := B) (S := S))

end QIso.VectorModel

