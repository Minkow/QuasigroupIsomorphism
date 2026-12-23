import Quasigroup.NormalSection

/-! Number all the colors on both sides with the same list.
This prevents the color type from growing along a tower. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
open Short Schreier Glue
universe u v w s
variable {G : Type u} [Group G]

structure Board (G : Type u) [Group G] where
  X : Type u
  small : Fintype X
  act : MulAction G X
  source : X → ℕ
  target : X → ℕ

attribute [instance] Board.small Board.act

namespace Board

def Match (b : Board G) (g : G) := ∀ x, b.source x = b.target (g • x)

def Fixed (b : Board G) (N : Subgroup G) := NormalSection.Kills N b.X

def degree (b : Board G) := Nat.card b.X

abbrev Answer (b : Board G) := {s : State G // (reply s).Correct b.Match}

variable {X : Type u} [MulAction G X] [Fintype X] {Z : Type v}
    (f h : X → Z)

def palette := Finset.univ.toList.map f ++ Finset.univ.toList.map h

theorem source_mem (x) : f x ∈ palette f h := by
  exact List.mem_append_left _ (List.mem_map.mpr ⟨x,by simp,rfl⟩)

theorem target_mem (x) : h x ∈ palette f h := by
  exact List.mem_append_right _ (List.mem_map.mpr ⟨x,by simp,rfl⟩)

variable [DecidableEq Z]

def number (G : Type u) [Group G] [MulAction G X] : Board G where
  X := X
  small := inferInstance
  act := inferInstance
  source x := (palette f h).idxOf (f x)
  target x := (palette f h).idxOf (h x)

theorem equal (g : G) : (number f h G).Match g ↔ ∀ x, f x = h (g • x) :=
  forall_congr' fun x => List.idxOf_inj (source_mem f h x) (target_mem f h (g • x))

theorem compact :
    let b := number f h G
    ∀ x, b.source x < 2*b.degree ∧ b.target x < 2*b.degree := by
  have e : 2 * (number f h G).degree = (palette f h).length := by
    change 2 * Nat.card X = _
    simp [palette,two_mul,Nat.card_eq_fintype_card]
  intro b x
  rw [show 2*b.degree = _ from e]
  exact ⟨List.idxOf_lt_length_iff.mpr (source_mem f h x),
    List.idxOf_lt_length_iff.mpr (target_mem f h x)⟩

end Board

end QIso.Shifts
