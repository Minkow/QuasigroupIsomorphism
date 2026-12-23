import Supplement.Colors.Tuples
import Supplement.Ranking.Vector

/-!
# A common set of ranks for both input tables

Number the two copies of the domain jointly. A value is named by
the first slot at which it occurs. The mathematical statement permits
arbitrary color types. The same labels are obtained by any correct
comparison procedure in the chosen slot order.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Colors
open Ranking
universe v
variable {X : Type} {Z : Type v} [Fintype X] (f h : X → Z)

abbrev Labels (A : Type) [Fintype A] (k : ℕ) :=
  Positions A k → Fin (2 * Nat.card (Positions A k))

def jointSlots (X : Type) [Fintype X] : X ⊕ X ≃ Fin (2 * Nat.card X) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Nat.card_eq_fintype_card,two_mul])

def rank (x : X ⊕ X) : Fin (2 * Nat.card X) :=
  lookup ((Comparison.classicalTest Z).encode (jointSlots X) (Sum.elim f h)) (jointSlots X x)

theorem rank_eq (x y : X ⊕ X) :
    rank f h x = rank f h y ↔ Sum.elim f h x = Sum.elim f h y :=
  (Comparison.classicalTest Z).faithful _ _ _ _

theorem rank_by (c : Comparison Z) (x : X ⊕ X) :
    lookup (c.encode (jointSlots X) (Sum.elim f h)) (jointSlots X x) = rank f h x :=
  c.same (Comparison.classicalTest Z) _ _ _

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
