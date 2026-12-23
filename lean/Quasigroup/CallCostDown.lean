import Quasigroup.CallCostRecord
import Quasigroup.AxisStepsLayer

/-! A subgroup restriction changes the cocycle by transport and keeps the returned charge. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1400000

variable (H : Subgroup G) {D E : AddSubgroup M} (k : InvariantUnder G D) (l : InvariantUnder G E)
    (s : InvariantUnder H D) (t : InvariantUnder H E)
open AxisSteps
set_option synthInstance.maxSize 8192

def restrictTo (f : Task G M b) : Task H M b :=
  fun S P w => (AxisSteps.restrict H (erase f) S P w,
    (f _ (relay H S P) w).2)

theorem restrict_eq (f : Task G M b) :
    erase (restrictTo H f) = AxisSteps.restrict H (erase f) := rfl

omit [DistribMulAction G M] in
theorem move (i j : DistribMulAction G M) (h : i = j) (f : @Task G _ _ M _ j b) :
    @erase G _ _ M _ i b ((congrArg (fun t => @Task G _ _ M _ t b) h).mpr f) =
      (congrArg (fun t => @Calls.Solver G _ _ M _ t) h).mpr (@erase G _ _ M _ j b f) := by
  subst j
  rfl

def down (f : letI := Section.layerAct k l; Task G (Section.Layer D E) b) :
    letI := Section.layerAct s t
    Task H (Section.Layer D E) b := by
  letI := Section.layerAct k l
  rw [natural H k l s t]
  exact restrictTo H f

theorem down_eq (f : letI := Section.layerAct k l; Task G (Section.Layer D E) b) :
    letI := Section.layerAct k l
    letI := Section.layerAct s t
    erase (down H k l s t f) = AxisSteps.down H k l s t (erase f) := by
  letI := Section.layerAct k l
  exact move _ _ (natural H k l s t) (restrictTo H f)

end QIso.CallCost

