import Quasigroup.RowGraphCheck

/-! One expansion does not change the generated relation. Equality after an expansion is an exact stopping condition. -/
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
open BatchSeed Glue.Grow

omit [Fintype α] in
theorem bigger : S ⊆ expand (pair P Q) S := by
  intro x h
  exact Finset.mem_union.mpr (.inl h)

omit [Fintype α] in
theorem span : (pair P Q).gen ↑(expand (pair P Q) S) = (pair P Q).gen ↑S := by
  rw [enlarged]
  apply Set.Subset.antisymm
  · exact (pair P Q).gen_le ((pair P Q).gen_closed _)
      (lower ((pair P Q).gen_closed _) ((pair P Q).seed _))
  exact (pair P Q).gen_mono (old _ _)

omit [Fintype α] in
theorem stop (h : expand (pair P Q) S = S) : (pair P Q).gen ↑S = ↑S := by
  have e : more (pair P Q) ↑S ⊆ ↑S := by rw [←enlarged,h]
  exact Set.Subset.antisymm
    ((pair P Q).gen_le (fun _ _ hx hy => e (both (pair P Q) hx hy)) Set.Subset.rfl)
    ((pair P Q).seed _)

omit [Fintype α] in
theorem grows (h : expand (pair P Q) S ≠ S) :
    S.card < (expand (pair P Q) S).card :=
  card_lt_card ⟨bigger P Q S,fun le => h (Finset.Subset.antisymm le (bigger P Q S))⟩

end QIso.RowGraph

