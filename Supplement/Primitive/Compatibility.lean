import Supplement.Primitive.SquarePrimitive
import Supplement.Primitive.Reduction

/-!
# Recovering the local input from the former global alternative

On degrees at least 25 the almost simple action itself suffices.
In smaller degrees its wreath square has degree at least 25 and
order twice the square. Thus no stronger small-degree estimate
is implicit in the reduction.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Primitive Factors Diagonal MulAction
universe u
attribute [local instance] Primitive.Square.action

theorem ComponentInput.of_full (old : Factors.PrimitiveSize.{u}) : ComponentInput.{u} := by
  intro T _ _ _ na other J h B m miss
  have s := inner_section h na
  have k := coset_faithful h miss
  have d := coset_degree h na miss
  haveI : Nontrivial (J ⧸ B) := Finite.one_lt_card_iff_nontrivial.mp (by rw [←B.index_eq_card]; omega)
  haveI : Nontrivial J := s.faithful.nontrivial
  rw [B.index_eq_card] at d ⊢
  constructor
  · intro big
    exact s.price old na other big (coset_primitive m) k
  intro _
  have sq := Square.square_section s (inside_normal h) (trivial_center h na)
  let x : J ⧸ B := QuotientGroup.mk (1 : J)
  have l : stabilizer J x = B := stabilizer_quotient B
  have p := Square.maximal_stabilizer (G := J) x (by rwa [l])
    (by rw [l]; exact Square.self_normalizing h na m miss)
  rw [←Square.order, pow_two, ←Nat.card_prod]
  exact sq.price old na other (by rw [Nat.card_prod]; exact Nat.mul_le_mul d d) p (Square.faithful sq k)

theorem component_iff_primitive : ComponentInput.{u} ↔ Factors.PrimitiveSize.{u} :=
  ⟨ComponentInput.full,ComponentInput.of_full⟩

end QIso.Supplement
