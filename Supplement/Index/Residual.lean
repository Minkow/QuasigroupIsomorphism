import Supplement.Index.Classical
import Supplement.Primitive.Compatibility

/-!
# Restricting the order hypothesis

The high-dimensional classical estimate applies to the restriction
of the faithful coset action to the inner automorphism group.
It controls even the full automorphism group in that degree.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Subgroup Factors Diagonal Primitive
universe u

def OrderInput : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ¬ LargeClassical T →
      ∀ (J : Subgroup (MulAut T)) (h : ContainsInner J) (B : Subgroup J), IsCoatom B →
        ¬ (Primitive.inside h).range ≤ B → ComponentCost B.index (bits J)

theorem OrderInput.components (a : OrderInput.{u}) : ComponentInput.{u} := by
  intro T _ _ _ na other J h B m miss
  by_cases c : LargeClassical T
  · let f := MulAction.toPermHom J (J ⧸ B)
    have b := c.order (f.comp (Primitive.inside h))
      ((coset_faithful h miss).comp (inside_injective h na))
    rw [←B.index_eq_card] at b
    exact ⟨fun _ => (monotone Nat.card_pos J.card_le_card_group).trans b.2,
      fun l => False.elim (by have := b.1; omega)⟩
  exact a T na other c J h B m miss

theorem OrderInput.full (a : OrderInput.{u}) : Factors.PrimitiveSize.{u} := a.components.full

theorem ComponentInput.restrict (a : ComponentInput.{u}) : OrderInput.{u} :=
  fun T _ _ _ na other _ => a T na other

theorem OrderInput.of_full (a : Factors.PrimitiveSize.{u}) : OrderInput.{u} :=
  (ComponentInput.of_full a).restrict

theorem order_iff_primitive : OrderInput.{u} ↔ Factors.PrimitiveSize.{u} :=
  ⟨OrderInput.full,OrderInput.of_full⟩

end QIso.Supplement
