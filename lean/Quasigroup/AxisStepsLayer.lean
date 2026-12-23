import Quasigroup.AxisStepsBuild

/-! The two induced actions on the same quotient need a proof of equality because their definitions can choose different lifts. Compare them on the image of the quotient map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000
theorem natural (H : Subgroup G) (k : InvariantUnder G D) (l : InvariantUnder G E)
    (a : InvariantUnder H D) (b : InvariantUnder H E) :
    letI := Section.layerAct k l
    Section.layerAct a b = H.instDistribMulActionSubtypeMem (α := Section.Layer D E) := by
  letI := Section.layerAct k l
  apply DistribMulAction.ext
  funext g x
  obtain ⟨y,rfl⟩ := (QuotientAddGroup.mk'_surjective (D.comap E.subtype)) x
  exact (Calls.project_act a b g y).trans (Calls.project_act k l g.val y).symm

def down [Finite G] (H : Subgroup G) (k : InvariantUnder G D) (l : InvariantUnder G E)
    (a : InvariantUnder H D) (b : InvariantUnder H E)
    (solve : letI := Section.layerAct k l; Calls.Solver G (Section.Layer D E)) :
    letI := Section.layerAct a b
    Calls.Solver H (Section.Layer D E) := by
  letI := Section.layerAct k l
  rw [natural H k l a b]
  exact restrict H solve

end QIso.AxisSteps

