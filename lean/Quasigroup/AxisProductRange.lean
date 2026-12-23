import Quasigroup.AxisProductDiagram

/-! The diagram and the stable derived term give exactly the same pairs of a natural motion and a module motion. The forward direction needs no solvability assumption. -/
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

theorem image :
    (diagram d central).range = (⨆ i, component π a i).map (π.prod ρ) := by
  rw [diagram,MonoidHom.noncommPiCoprod_range,Subgroup.map_iSup]
  exact iSup_congr (local_range d central)

theorem lift (w : ∀ i, Covering π a i) :
    ∃ x ∈ finalPart G a, π x = natural π a w ∧ ρ x = motion d central w := by
  have h : (diagram d central).range ≤ (finalPart G a).map (π.prod ρ) := by
    rw [image]
    exact map_mono (iSup_le (inside π a))
  obtain ⟨x,m,e⟩ := h (show diagram d central w ∈ (diagram d central).range from ⟨w,rfl⟩)
  rw [value] at e
  exact ⟨x,m,congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem exact [IsSolvable π.ker] :
    (diagram d central).range = (finalPart G a).map (π.prod ρ) := by
  have h := product_equals d.full d.perfect
    (d.mass.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  simp only [Finset.sup_eq_iSup,Finset.mem_univ,iSup_pos] at h
  rw [image,h]

theorem represent [IsSolvable π.ker] {x : G} (m : x ∈ finalPart G a) :
    ∃ w, natural π a w = π x ∧ motion d central w = ρ x := by
  obtain ⟨w,e⟩ := (exact d central).ge (show (π.prod ρ) x ∈ (finalPart G a).map (π.prod ρ) from
    ⟨x,m,rfl⟩)
  rw [value] at e
  exact ⟨w,congrArg Prod.fst e,congrArg Prod.snd e⟩

omit [Finite G] [Fintype ι] in
include d in
theorem onto : Function.Surjective (natural π a) := by
  intro y
  choose x h using fun i => d.onto_roof i (y i)
  exact ⟨x,funext h⟩

end QIso.AxisProduct

