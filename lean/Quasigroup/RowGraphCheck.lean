import Quasigroup.RowGraphSufficient

/-! The executable check needs only finite sets, two images and a Boolean test on each surviving pair. The cardinality guard discards oversized relations before inspecting colors. -/
set_option autoImplicit false
namespace QIso.RowGraph
open Glue Equiv Function
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
    (P : Table α) (Q : Table β) (e : α ≃ β) (A : Set α)
set_option maxHeartbeats 2800000
open Finset
variable [Fintype α] [DecidableEq α] [DecidableEq β]
    (ink : α → β → Bool) (S : Finset (α × β))

def safe : Bool :=
  decide (S.card ≤ Fintype.card α) &&
  decide ((S.image Prod.fst).card = S.card) &&
  decide ((S.image Prod.snd).card = S.card) &&
  decide (∀ p ∈ S, ink p.1 p.2 = true)

omit [DecidableEq β] in
theorem small (h : Set.InjOn Prod.fst (↑S : Set (α × β))) :
    S.card ≤ Fintype.card α := by
  rw [← Finset.card_image_iff.mpr h]
  exact Finset.card_le_univ _

theorem safe_iff : safe ink S = true ↔ Valid (fun x y => ink x y = true) ↑S := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq,Finset.card_image_iff]
  exact ⟨fun h => ⟨h.1.1.2,h.1.2,h.2⟩,fun h => ⟨⟨⟨small S h.1,h.1⟩,h.2.1⟩,h.2.2⟩⟩

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem restrict {D : α → β → Prop} {X Y : Set (α × β)} (le : X ⊆ Y) (v : Valid D Y) :
    Valid D X :=
  ⟨v.1.mono le,v.2.1.mono le,fun x h => v.2.2 x (le h)⟩

end QIso.RowGraph

