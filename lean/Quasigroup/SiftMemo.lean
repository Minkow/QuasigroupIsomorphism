import Quasigroup.SiftReader

/-! Retain the strong table until the generated subgroup grows. No membership table is rebuilt for a discarded letter. The returned list nevertheless agrees with the original filter in order and multiplicity. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {U : List X} {b k n q : ℕ}

structure Memo (G : Type u) (X : Type v) where
  selected : List G
  reader : Reader G X

def reset (U : List X) (b : ℕ) (S : List G) : Memo G X := ⟨S,prepare U b S⟩

def update (U : List X) (b : ℕ) (R : Memo G X) (g : G) : Memo G X :=
  if R.reader.test g then R else reset U b (g::R.selected)

def memo (U : List X) (b : ℕ) : List G → Memo G X
  | [] => reset U b []
  | g::S => update U b (memo U b S) g

theorem memo_eq (U : List X) (b : ℕ) (S : List G) :
    memo U b S = reset U b (select (member U b) S) := by
  induction S with
  | nil => rfl
  | cons g S ih =>
    rw [memo,ih,update,select]
    dsimp only [reset, Reader.test, prepare, member]
    split <;> rfl

theorem chosen (U : List X) (b : ℕ) (S : List G) :
    (memo U b S).selected = select (member U b) S := by rw [memo_eq]; rfl

theorem kept (U : List X) (b : ℕ) (S : List G) :
    (memo U b S).reader = prepare U b (memo U b S).selected := by rw [memo_eq]; rfl

variable [Finite X] (size : Nat.card X ≤ b) (base : Base (⊤ : Subgroup G) U)
include size base

theorem memo_ok (S : List G) (g : G) :
    (memo U b S).reader.test g = true ↔ g ∈ groupOf S := by
  rw [kept,prepare_exact size base,chosen,Short.generates (decides size base)]

theorem memo_short [Finite G] (cap : Nat.card G ≤ 2^q) (S : List G) :
    (memo U b S).selected.length ≤ q := by
  rw [chosen]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (Short.short (decides size base) S).trans
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans cap

end QIso.Sims

