import Supplement.Index.AllLinear
import Supplement.Primitive.Compatibility

/-!
# Restricting the order hypothesis

The estimates for projective linear groups and high-dimensional
classical groups apply to the restriction
of the faithful coset action to the inner automorphism group.
In the small linear cases keep the order of the acting subgroup.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Subgroup Factors Diagonal Primitive
universe u

def OrderInput : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T], Nonabelian T →
    (∀ l, ¬ Factors.Alternating T l) → ¬ SLImage T → ¬ ClassicalFrom 17 T →
      ∀ (J : Subgroup (MulAut T)) (h : ContainsInner J) (B : Subgroup J), IsCoatom B →
        ¬ (Primitive.inside h).range ≤ B → ComponentCost B.index (bits J)

theorem OrderInput.components (a : OrderInput.{u}) : ComponentInput.{u} := by
  intro T _ _ _ na other J h B m miss
  let f := MulAction.toPermHom J (J ⧸ B)
  have inj : Function.Injective f := coset_faithful h miss
  by_cases l : SLImage T
  · rw [B.index_eq_card]
    exact l.order na J h f inj
  by_cases c : ClassicalFrom 17 T
  · have b := c.order (f.comp (Primitive.inside h)) (inj.comp (inside_injective h na))
    rw [←B.index_eq_card] at b
    exact ⟨fun _ => (monotone Nat.card_pos J.card_le_card_group).trans b.2,
      fun _ => False.elim (by have := b.1; omega)⟩
  exact a T na other l c J h B m miss

theorem OrderInput.full (a : OrderInput.{u}) : Factors.PrimitiveSize.{u} := a.components.full

theorem ComponentInput.restrict (a : ComponentInput.{u}) : OrderInput.{u} :=
  fun T _ _ _ na other _ _ => a T na other

theorem OrderInput.of_full (a : Factors.PrimitiveSize.{u}) : OrderInput.{u} :=
  (ComponentInput.of_full a).restrict

theorem order_iff_primitive : OrderInput.{u} ↔ Factors.PrimitiveSize.{u} :=
  ⟨OrderInput.full,OrderInput.of_full⟩

end QIso.Supplement
