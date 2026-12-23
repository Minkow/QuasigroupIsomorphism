import Quasigroup.CosetQuery

/-! Lift a generated subgroup through an arbitrary projection,
relative to the subgroup still allowed at the current node. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {C : Type v} [Group C] {S : List G}
  {f : G →* C}

theorem project (f : G →* C) (S : List G) : groupOf (S.map f) = (groupOf S).map f := by
  rw [groupOf,groupOf,MonoidHom.map_closure]
  congr 1
  ext
  simp only [Set.mem_setOf_eq,List.mem_map,Set.mem_image]

structure Lifter (G : Type u) (C : Type v) where
  kernel : List G
  back : C → G

structure Exact (L : Lifter G C) (f : G →* C) (S : List G) : Prop where
  kernel : groupOf L.kernel = groupOf S ⊓ f.ker
  lift : ∀ c ∈ (groupOf S).map f, L.back c ∈ groupOf S ∧ f (L.back c) = c

namespace Lifter

def lifts (L : Lifter G C) (R : List C) := L.kernel ++ R.map L.back

def pull (L : Lifter G C) (s : State C) : State G :=
  s.map fun q => (L.back q.1,L.lifts q.2)

end Lifter

namespace Exact
variable {L : Lifter G C} {R : List C} (h : Exact L f S) (valid : groupOf R ≤ (groupOf S).map f)
include h valid

theorem image_le : groupOf (L.lifts R) ≤ groupOf S ⊓ (groupOf R).comap f := by
  apply (Subgroup.closure_le _).mpr
  intro g m
  rcases List.mem_append.mp m with k|k
  · have t : g ∈ groupOf L.kernel := Subgroup.subset_closure k
    rw [h.kernel] at t
    exact ⟨t.1,by change f g ∈ groupOf R; rw [MonoidHom.mem_ker.mp t.2]; exact Subgroup.one_mem _⟩
  obtain ⟨c,a,rfl⟩ := List.mem_map.mp k
  have v : c ∈ groupOf R := Subgroup.subset_closure a
  have b := h.lift c (valid v)
  exact ⟨b.1,by change f (L.back c) ∈ groupOf R; rw [b.2]; exact v⟩

theorem onto : groupOf R ≤ (groupOf (L.lifts R)).map f := by
  apply (Subgroup.closure_le _).mpr
  intro c m
  refine Subgroup.mem_map.mpr ⟨L.back c,Subgroup.subset_closure
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)),?_⟩
  exact (h.lift c (valid (Subgroup.subset_closure m))).2

theorem lifts_eq : groupOf (L.lifts R) = groupOf S ⊓ (groupOf R).comap f := by
  refine le_antisymm (h.image_le valid) ?_
  intro g m
  obtain ⟨t,mt,e⟩ := Subgroup.mem_map.mp (h.onto valid m.2)
  have step : t⁻¹*g ∈ groupOf L.kernel := by
    rw [h.kernel]
    refine ⟨(groupOf S).mul_mem ((groupOf S).inv_mem (h.image_le valid mt).1) m.1,?_⟩
    change f (t⁻¹*g) = 1
    rw [map_mul,map_inv,e,inv_mul_cancel]
  have le : groupOf L.kernel ≤ groupOf (L.lifts R) :=
    Subgroup.closure_mono fun _ m => List.mem_append_left _ m
  simpa only [mul_inv_cancel_left] using (groupOf _).mul_mem mt (le step)

end Exact
end QIso.Sims
