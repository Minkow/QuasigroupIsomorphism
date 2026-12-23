import Supplement.Colors.Tuples

/-!
# A common set of ranks for both input tables

Choose a representative of each value among all occupied positions.
This gives a joint coding by at most twice the number of positions,
also for an empty set of positions. It asserts no sorting time.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Colors
universe v
variable {X : Type} {Z : Type v} [Fintype X] (f h : X → Z)

def jointSlots (X : Type) [Fintype X] : X ⊕ X ≃ Fin (2 * Nat.card X) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Nat.card_eq_fintype_card,two_mul])

def index (v : Set.range (Sum.elim f h)) : Fin (2 * Nat.card X) :=
  jointSlots X (Classical.choose v.2)

theorem index_injective : Function.Injective (index f h) := by
  intro x y t
  have j := (jointSlots X).injective t
  apply Subtype.ext
  exact (Classical.choose_spec x.2).symm.trans
    ((congrArg (Sum.elim f h) j).trans (Classical.choose_spec y.2))

def rank (x : X ⊕ X) := index f h ⟨Sum.elim f h x,x,rfl⟩

theorem rank_eq (x y : X ⊕ X) :
    rank f h x = rank f h y ↔ Sum.elim f h x = Sum.elim f h y :=
  (index_injective f h).eq_iff.trans Subtype.ext_iff

def left (x : X) := rank f h (.inl x)
def right (x : X) := rank f h (.inr x)

variable {G : Type} [Group G] [MulAction G X]

theorem preserves_rank (g : G) :
    Preserves (left f h) (right f h) g ↔ Preserves f h g :=
  forall_congr' fun x => rank_eq f h (.inl x) (.inr (g • x))

theorem stabilizer_rank :
    stabilizer G (left f h) = stabilizer G f := by
  ext g
  exact forall_congr' fun x => rank_eq f h (.inl x) (.inl (g • x))

end QIso.Supplement.Colors
