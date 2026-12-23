import Quasigroup.LayerCall
import Quasigroup.TestComposition

/-! The base action on actual batch names, on short lists, and
on their underlying sets of points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Active Equiv Finset
universe u v w t s r
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a : ℕ}
    {G : Type v} [Group G] {H : Type w} [Group H] {π : H →* G}
    {K : V.Names → Type t} [∀ i, Group (K i)] {D : Extension K π}

structure NameAction (V : Family P) (G : Type v) [Group G] where
  ρ : G →* Perm V.Names
  zero : ∀ g, ρ g V.zero = V.zero

namespace NameAction
variable (L : NameAction V G)

theorem live (g : G) (i : V.Names) : L.ρ g i ∈ V.active ↔ i ∈ V.active := by
  have h : L.ρ g i = V.zero ↔ i = V.zero :=
    ⟨fun e => (L.ρ g).injective (e.trans (L.zero _).symm),fun e => e.symm ▸ L.zero g⟩
  simp only [active,mem_erase,mem_univ,and_true,ne_eq,h]

theorem legal (g : G) (J : Finset V.Names) :
    (J ⊆ V.active ∧ J.card ≤ a) ↔
    ((L.ρ g).finsetCongr J ⊆ V.active ∧ ((L.ρ g).finsetCongr J).card ≤ a) := by
  change _ ↔ J.map (L.ρ g).toEmbedding ⊆ V.active ∧ (J.map (L.ρ g).toEmbedding).card ≤ a
  rw [card_map]
  apply and_congr_left'
  refine ⟨fun h i hi => ?_,fun h i hi => ?_⟩
  · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (L.live g _).mpr (h hj)
  exact (L.live g _).mp (h (mem_map_of_mem (L.ρ g).toEmbedding hi))

def lists (a : ℕ) : G →* Perm (V.Strip a) where
  toFun g := (L.ρ g).finsetCongr.subtypeEquiv (L.legal g)
  map_one' := by
    apply Equiv.ext
    intro J
    apply Subtype.ext
    change J.val.map (L.ρ 1).toEmbedding = J.val
    rw [map_one]
    exact Finset.map_refl
  map_mul' g h := by
    apply Equiv.ext
    intro J
    apply Subtype.ext
    change J.val.map (L.ρ (g*h)).toEmbedding =
      (J.val.map (L.ρ h).toEmbedding).map (L.ρ g).toEmbedding
    rw [map_map,map_mul]
    rfl

theorem member (g : G) (J : V.Strip a) (i : V.Names) :
    L.ρ g i ∈ (L.lists a g J).val ↔ i ∈ J.val := by
  change L.ρ g i ∈ J.val.map (L.ρ g).toEmbedding ↔ _
  rw [mem_map_equiv,Equiv.symm_apply_apply]

end NameAction
end QIso.Glue.Family
