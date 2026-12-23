import Quasigroup.SiftProjection
import Quasigroup.FlagScanDeck

/-! A listing and an equality test accompany an action. A disjoint union uses the supplied listings on each side. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
open FlagScan
variable {X Y : Type u}

def alphabet (X : Type u) [Finite X] : Deck X :=
  letI := Fintype.ofFinite X
  Deck.ofList Finset.univ.toList (by simp)

theorem alphabet_size (L : Deck X) : L.entries.length = Nat.card X := by
  letI := L.present
  rw [L.size,Nat.card_eq_fintype_card]

def push [DecidableEq Y] (L : Deck X) (f : X → Y) (h : Function.Surjective f) : Deck Y :=
  Deck.ofList (L.entries.map f) (fun y => by
    obtain ⟨x,rfl⟩ := h y
    exact List.mem_map.mpr ⟨x,L.all _,rfl⟩)

theorem push_bound [DecidableEq Y] (L : Deck X) (f : X → Y) (h : Function.Surjective f) :
    (push L f h).entries.length ≤ L.entries.length := by
  rw [alphabet_size,alphabet_size]
  letI := L.present
  exact Nat.card_le_card_of_surjective f h
end QIso.FibreAction

