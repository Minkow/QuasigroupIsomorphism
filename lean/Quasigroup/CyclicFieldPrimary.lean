import Quasigroup.CyclicFieldSimple
import Quasigroup.FlagScanDeck

/-! Retain the order of the selected subspace by filtering the original list. The canonical computational input is a list of vectors, with proof of coverage and decidable equality. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

open FlagScan

def listOf (A : Deck X) (x : X) : Deck (primary S x) :=
  let B := cyclic S x
  let L := A.entries.filter fun y => decide (y ∈ B)
  let w : ∀ y ∈ L, y ∈ primary S x := fun y t =>
    show y ∈ B from of_decide_eq_true (List.mem_filter.mp t).2
  Deck.ofList (L.attachWith (· ∈ primary S x) w)
    (fun y => (List.mem_attachWith w y).mpr
      (List.mem_filter.mpr ⟨A.all _,decide_eq_true y.property⟩))

theorem length (A : Deck X) (x : X) :
    (listOf S A x).entries.length = (cyclic S x).card := by
  letI := (listOf S A x).present
  rw [Deck.size,←Nat.card_eq_fintype_card]
  exact (Nat.card_coe_set_eq (↑(cyclic S x) : Set X)).trans (Set.ncard_coe_finset _)

theorem bound (A : Deck X) (x : X) :
    (listOf S A x).entries.length ≤ A.entries.length := by
  rw [length,Deck.size A]
  exact Finset.card_le_univ _
end QIso.CyclicField

