import Quasigroup.GroupReply

/-! When every solution lies in a subgroup, restrict the returned
generators individually. There is no subgroup-intersection problem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Reply
universe u
variable {G : Type u} [Group G] (H : Subgroup G)

theorem closure_restrict {S : Set G} (incl : S ⊆ H) (x : H) :
    x ∈ Subgroup.closure (H.subtype ⁻¹' S) ↔ x.val ∈ Subgroup.closure S := by
  have eq : H.subtype '' (H.subtype ⁻¹' S) = S := by
    apply Set.Subset.antisymm
    · exact Set.image_preimage_subset _ _
    exact fun s hs => ⟨⟨s,incl hs⟩,hs,rfl⟩
  have m := MonoidHom.map_closure H.subtype (H.subtype ⁻¹' S)
  rw [eq] at m
  rw [← m,Subgroup.mem_map]
  exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,hy,e⟩ => (show y=x from Subtype.ext e) ▸ hy⟩

def narrow {P : G → Prop} (w : Reply G) (ok : w.Correct P) (incl : ∀ x, P x → x ∈ H) :
    {t : Reply H // t.Correct (fun x => P x.val)} := by
  cases w with
  | no => exact ⟨.no,fun x => ok x.val⟩
  | yes r S =>
    have hr := incl r (contains ok)
    have gen : S ⊆ H := by
      intro s hs
      have h := incl (r*s) ((ok _).mpr (mem_coset.mpr ⟨s,Subgroup.subset_closure hs,rfl⟩))
      simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem hr) h
    refine ⟨.yes ⟨r,hr⟩ (H.subtype ⁻¹' S),fun x => (ok x.val).trans ?_⟩
    exact (closure_restrict H gen ((⟨r,hr⟩ : H)⁻¹*x)).symm

end QIso.Glue.Reply
