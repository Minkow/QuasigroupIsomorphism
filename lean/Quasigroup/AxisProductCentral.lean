import Quasigroup.AxisStepsProgram
import Mathlib.GroupTheory.NoncommPiCoprod

/-! Modulo the action kernel, distinct perfect axes commute. The quotient used for a single axis remembers both the natural coordinate and the action. -/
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

theorem inside (π : G →* ∀ i, C i) (a : ℕ) (i : ι) :
    component π a i ≤ finalPart G a := derived_mono le_top _

include d in
theorem away {i j : ι} (h : i ≠ j) :
    ⁅component π a i,component π a j⁆ ≤ π.ker := by
  apply commutator_le.mpr
  intro x m y n
  have c := components d.full d.perfect a
  rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
  funext l
  by_cases e : i = l
  · subst l; simp [c.off j y n i h.symm]
  simp [c.off i x m l e]

include d central in
theorem cross [Finite G] {i j : ι} (h : i ≠ j) :
    ⁅component π a i,component π a j⁆ ≤ (π.prod ρ).ker := by
  have e := away d h
  have k : ⁅component π a i,component π a j⁆ ≤ ρ.ker := by
    rw [←InnerLayer.idempotent (d.axis_perfect i) (R := component π a j)]
    exact (commutator_mono (inside π a i) e).trans central
  intro x m
  exact Prod.ext (MonoidHom.mem_ker.mp (e m)) (MonoidHom.mem_ker.mp (k m))

include d central in
theorem local_zero (i : ι) :
    part (localRead π a i) ≤ ((π.prod ρ).comp (component π a i).subtype).ker := by
  intro x h
  have m : x.val ∈ ⁅component π a i,component π a i ⊓ π.ker⁆ := by
    rw [←return_part (components d.full d.perfect a) i]
    exact ⟨x,h,rfl⟩
  have bound : ⁅component π a i,component π a i ⊓ π.ker⁆ ≤ ⁅finalPart G a,π.ker⁆ :=
    commutator_mono (inside π a i) inf_le_right
  exact Prod.ext (MonoidHom.mem_ker.mp (commutator_le_right _ _ (bound m)))
    (MonoidHom.mem_ker.mp (central (bound m)))

end QIso.AxisProduct

