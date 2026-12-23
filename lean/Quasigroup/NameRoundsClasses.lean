import Quasigroup.NameLiftAdvance
import Quasigroup.OutlinePlan

/-! Use the stable-name quotient at the end, but store a single literal row for each distinct class at every preceding round. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000

scoped instance slotFintype : Fintype Slot where
  elems := {.product,.first,.second}
  complete x := by cases x <;> simp

theorem slots : Nat.card Slot = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

abbrev relation (A : Profile P V) (j : ℕ) := atRound P ↑A.H.S A.E j
abbrev Index (A : Profile P V) (j : ℕ) := Quotient (relation A j)
abbrev label (A : Profile P V) (j : ℕ) := Quotient.mk (relation A j)

theorem size (A : Profile P V) (j : ℕ) :
    Nat.card (Index A j) ≤ Fintype.card α := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective (label A j) Quotient.mk_surjective

abbrev Start (V : Type u) := PUnit.{u+1} ⊕ V
abbrev More (I : Type u) := I ⊕ Slot × I × I

variable {X : Type u} [Fintype X]
def writeRow (s : Set X) := Finset.univ.filter (fun x => x ∈ s)

theorem entry (s : Set X) (x : X) : x ∈ writeRow s ↔ x ∈ s := by
  simp [writeRow]

def encode (A : Profile P V) (j : ℕ) (u : α → Set X)
    (eq : ∀ x y, relation A j x y ↔ u x = u y) : Rows (Index A j) X where
  row := Quotient.lift (fun x => writeRow (u x))
    (fun x y e => congrArg writeRow ((eq x y).mp e))
  inj := by
    intro i k
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective k
    intro h
    apply Quotient.sound
    apply (eq _ _).mpr
    exact Set.ext fun a => (entry _ _).symm.trans
      ((Finset.ext_iff.mp (show writeRow (u x) = writeRow (u y) from h) a).trans (entry _ _))

end QIso.NameRounds

