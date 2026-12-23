import Quasigroup.CutRouterPreimage

/-! The inverse image is recovered exactly. Compression by the original membership procedure is performed before the derived scan. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open Subgroup Separation Short Gluing Gluing.Calls
universe u v w
variable {G : Type u} [Group G] {C : Type v} [Group C]
    {π : G →* C} {S : Subgroup G} {a n : ℕ}
set_option maxHeartbeats 980000

namespace Presentation
variable (p : Presentation π) [Finite G]

variable (w : p.Model) (T : List C) (gen : groupOf T = S.map π) (ker : π.ker ≤ S)

omit [Finite G] in
include gen ker in
theorem initial : groupOf (p.raw w T) = S := by
  have u : groupOf (p.roots w T) ≤ (groupOf p.seeds).map p.data.view := by
    rw [p.recorded w T gen,p.full]; exact map_mono le_top
  rw [raw,p.firstExact.lifts_eq u,p.full,inf_eq_right.mpr le_top,p.recorded w T gen]
  apply le_antisymm _ (Subgroup.le_comap_map _ _)
  intro g m
  obtain ⟨x,hx,e⟩ := m
  have k : x⁻¹*g ∈ S := ker (by
    rw [MonoidHom.mem_ker,map_mul,map_inv,(p.same _ _).mp e,inv_mul_cancel])
  simpa only [mul_inv_cancel_left] using S.mul_mem hx k

def shorten := select p.member (p.raw w T)

include gen ker in
omit [Finite G] in
theorem short_gen : groupOf (p.shorten w T) = S :=
  (Short.generates p.exact _).trans (p.initial w T gen ker)

include gen ker in
def seedsAt : Seed S := by
  let F := p.shorten w T
  have e : groupOf F = S := p.short_gen w T gen ker
  let L : List S := F.attach.map fun q => ⟨q.val,e ▸
    (show q.val ∈ groupOf F from subset_closure q.property)⟩
  refine ⟨L,?_,?_⟩
  · apply Subgroup.map_injective S.subtype_injective
    rw [←MonoidHom.range_eq_map,Subgroup.range_subtype,←Sims.project]
    have a : L.map S.subtype = F := by
      unfold L; rw [List.map_map]
      exact (List.attach_map_val (l := F) (f := id)).trans (List.map_id _)
    rwa [a]
  unfold L
  rw [List.length_map,List.length_attach]
  exact (Short.short p.exact _).trans (Subgroup.card_le_card_group _)

end Presentation

end QIso.CutRouter

