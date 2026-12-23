import Quasigroup.LocatedCount

/-! Blocks after point refinement need not be unions of old orbits. The names they meet still generate exactly the right table. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
  {H : Stage P} {K : Stage Q} {M : Stage R}

namespace Stage
variable (H : Stage P) (A : Finset H.Orbits)

def touched (X : Set α) : Finset H.Orbits :=
  univ.filter fun i => ∃ x ∈ X, H.index x = i

theorem hit {X : Set α} {i : H.Orbits} :
    i ∈ H.touched X ↔ ∃ x ∈ X, H.index x = i :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem touched_union (X Y : Set α) : H.touched (X ∪ Y) = H.touched X ∪ H.touched Y := by
  ext i
  simp only [H.hit,mem_union,Set.mem_union]
  grind

theorem generated_by (X : Set α) :
    (↑(H.spanned (H.touched X)) : Set α) = P.gen (↑H.S ∪ X) := by
  apply Set.Subset.antisymm
  · have old := (Set.subset_union_left (s := (↑H.S : Set α)) (t := X)).trans (P.seed _)
    intro y hy
    apply P.gen_le (P.gen_closed _) _ (H.member.mp hy)
    intro a ha
    rcases ha with e|h
    · exact old ((H.root_iff a).mp e)
    obtain ⟨x,hx,t⟩ := H.hit.mp h
    exact (P.reach_inside old (P.gen_closed _) (H.same.mp t)).mp (P.seed _ (Or.inr hx))
  apply P.gen_le (H.saturated _) (Set.union_subset (H.contains _) ?_)
  exact fun y hy => H.contains_name (H.hit.mpr ⟨y,hy,rfl⟩)

theorem touched_size {X : Set α} {m : ℕ} (small : (P.gen (↑H.S ∪ X)).ncard ≤ H.S.card*m) :
    (H.touched X).card ≤ m := by
  rw [← H.generated_by,Set.ncard_coe_finset,mul_comm] at small
  apply Nat.le_of_mul_le_mul_right _ H.positive
  apply le_trans _ small
  apply H.count_names
  intro i hi
  obtain ⟨x,rfl⟩ := H.onto i
  exact ⟨x,H.contains_name hi,rfl⟩

theorem all_touched : H.spanned (H.touched Set.univ) = univ :=
  eq_univ_of_forall fun x => H.contains_name (H.hit.mpr ⟨x,Set.mem_univ _,rfl⟩)

end Stage

end QIso.Geometry

