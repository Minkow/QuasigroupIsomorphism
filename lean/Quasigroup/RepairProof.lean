import Quasigroup.RepairKernel

/-! Generating the exact stabilizer from the repaired list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Short Glue Schreier
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] {π : G →* B} (P : Patch G M)

namespace Quiet
variable (q : Quiet π M) {fix : M → State G}
    (solve : P.Correction π.ker fix)

include solve
theorem regenerate {S Y : List G} (gen : groupOf S = P.through (q.stable P))
    (kern : groupOf Y = P.homogeneous ⊓ π.ker) :
    groupOf (S.map (Repair.adjust fix P.error) ++ Y) = P.homogeneous := by
  have good (t) (mt : t ∈ S) := q.repair_hom P solve (t := t)
    (show t ∈ P.through (q.stable P) by rw [← gen]; exact Subgroup.subset_closure mt)
  let Z := S.map (Repair.adjust fix P.error)
  have same : π '' {g | g ∈ Z} = π '' {g | g ∈ S} := by
    ext b
    constructor
    · rintro ⟨g,m,rfl⟩
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
      exact ⟨t,mt,(good t mt).2.symm⟩
    rintro ⟨g,m,rfl⟩
    exact ⟨_,List.mem_map_of_mem m,(good _ m).2⟩
  have e : {g | g ∈ Z ++ Y} = {g | g ∈ Z} ∪ {g | g ∈ Y} := by ext; simp
  change groupOf (Z ++ Y) = _
  rw [groupOf,e]
  refine generate_lifts π _ _ _ ?_ ?_ kern
  · intro g m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact (good t mt).1
  rw [same,← MonoidHom.map_closure]
  change (groupOf S).map π = _
  rw [gen,q.projected P solve]

end Quiet
end QIso.Gluing.Patch
