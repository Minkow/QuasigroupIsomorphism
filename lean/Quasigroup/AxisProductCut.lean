import Quasigroup.AxisProductRange

/-! Pull back only the natural projection of the retained subgroup. The central fibers of the covering groups never enter the index. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {L : Type v} [Group L] {ρ : G →* L}
    {a b m p : ℕ} {pn : ι → ℕ} (d : Chart π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ ρ.ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι]

variable (E : Subgroup (∀ i, Covering π a i))
set_option synthInstance.maxHeartbeats 150000

abbrev source (E : Subgroup (∀ i, Covering π a i)) :=
  (E.map (natural π a)).comap π

abbrev right (E : Subgroup (∀ i, Covering π a i)) :=
  (π.comp (source E).subtype).ker

def left := (finalPart G a ⊓ (E.map (diagram d central)).comap (π.prod ρ)).subgroupOf (source E)

omit [Finite G] [Fintype ι] in
include d in
theorem index : (source E).index = (E.map (natural π a)).index :=
  index_comap_of_surjective _ d.full

omit [Finite G] [Fintype ι] in
theorem right_mem (x : source E) : x ∈ right E ↔ x.val ∈ π.ker := Iff.rfl

omit [Finite G] [Fintype ι] in
theorem soluble [IsSolvable π.ker] : IsSolvable (right E) := by
  let f : right E →* π.ker :=
    ((source E).subtype.comp (right E).subtype).codRestrict π.ker (fun x => x.property)
  exact solvable_of_solvable_injective (f := f) (fun _ _ h => Subtype.ext (Subtype.ext
    (congrArg (fun y : π.ker => y.val) h)))

theorem left_parts (x : left d central E) :
    x.val.val ∈ finalPart G a ∧ ∃ w ∈ E, natural π a w = π x.val.val ∧
      motion d central w = ρ x.val.val := by
  obtain ⟨w,m,e⟩ := x.property.2
  rw [value] at e
  exact ⟨x.property.1,w,m,congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem admit (w : ∀ i, Covering π a i) (m : w ∈ E) :
    ∃ x : left d central E, π x.val.val = natural π a w ∧ ρ x.val.val = motion d central w := by
  obtain ⟨x,k,e,t⟩ := lift d central w
  have f : diagram d central w = (π.prod ρ) x := by rw [value,←e,←t]; rfl
  exact ⟨⟨⟨x,⟨w,m,e.symm⟩⟩,k,w,m,f⟩,e,t⟩

end QIso.AxisProduct

