import Quasigroup.VectorModelCache
import Quasigroup.PaintBits

/-! The two bit colors and the labels of the original rows form the entire palette. Numbering never scans the much larger auxiliary graph. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {S : List G} {e : G → I → R} {ρ : G →* Equiv.Perm I}
set_option maxHeartbeats 720000

variable {X : Type u} {Y : Type v} {K : Type t} {D : K → Type l}

variable {Z : Type t} [DecidableEq Z] (O : Deck I) (a b : Pattern I R Z)

def palette := O.entries.map a.label ++ O.entries.map b.label

def slot {Y : Type l} [DecidableEq Y] (P : List Y) (y : Y) : ℕ := P.idxOf y

theorem slot_inj {Y : Type l} [DecidableEq Y] {P : List Y} {a b : Y} (u : a ∈ P) (v : b ∈ P) :
    slot P a = slot P b ↔ a = b := List.idxOf_inj u v

theorem slot_bound {Y : Type l} [DecidableEq Y] {P : List Y} {a : Y} (h : a ∈ P) :
    slot P a < P.length := List.idxOf_lt_length_iff.mpr h

def number (P : List (Option Z)) : Option Z ⊕ Bool → ℕ
  | .inl z => (slot P z) + 2
  | .inr x => x.toNat

omit [AddCommGroup R] [DecidableEq Z] in
theorem available (i : I) : a.label i ∈ palette O a b ∧ b.label i ∈ palette O a b :=
  ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,O.all _,rfl⟩),
    List.mem_append_right _ (List.mem_map.mpr ⟨_,O.all _,rfl⟩)⟩

omit [AddCommGroup R] [DecidableEq Z] in
theorem short : (palette O a b).length = 2*Nat.card I := by
  letI := O.present
  simp [palette,Deck.size,two_mul,Nat.card_eq_fintype_card]

def Known (P : List (Option Z)) : Option Z ⊕ Bool → Prop
  | .inl z => z ∈ P
  | .inr _ => True

theorem agree {P : List (Option Z)} {x y : Option Z ⊕ Bool} (u : Known P x) (v : Known P y) :
    number P x = number P y ↔ x = y := by
  rcases x with i|(_|_) <;> rcases y with j|(_|_) <;> simp [number]
  exact slot_inj u v

theorem below {P : List (Option Z)} {x : Option Z ⊕ Bool} (h : Known P x) :
    number P x < P.length + 2 := by
  rcases x with z|(_|_)
  · exact Nat.add_lt_add_right (slot_bound h) _
  · simp [number]
  · simp [number]

end QIso.VectorModel

