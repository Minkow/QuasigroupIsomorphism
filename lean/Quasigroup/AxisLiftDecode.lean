import Quasigroup.AxisLiftGenerators
import Mathlib.LinearAlgebra.GeneralLinearGroup

/-! Decode the explicit matrix list on the supplied prime axis. The coordinate ring, including dimension zero, is the one used to encode the retained axes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
variable {ε : ℝ}
variable (a : Axis.{u})
set_option maxHeartbeats 2500000

abbrev decode := Units.mapEquiv a.coords.symm.toRingEquiv.toMulEquiv

def toPoint : a.Ringˣ →* AddAut a.V where
  toFun M := (LinearMap.GeneralLinearGroup.toLinearEquiv (decode a M)).toAddEquiv
  map_one' := by
    ext x
    change (decode a 1).val x = x
    rw [map_one]
    rfl
  map_mul' M N := by
    ext x
    change (decode a (M*N)).val x = (decode a M).val ((decode a N).val x)
    rw [map_mul]
    rfl

theorem back (g : AddAut a.V) : toPoint a (a.matrix g) = g := by
  ext x
  change (a.coords.symm (a.coords (a.action g))) x = g x
  rw [AlgEquiv.symm_apply_apply]
  rfl

def keys := (matrices a).map (toPoint a)

theorem whole : groupOf (keys a) = ⊤ := by
  rw [keys,Sims.project,all_matrices]
  exact Subgroup.map_top_of_surjective _ (fun g => ⟨a.matrix g,back a g⟩)

theorem keys_length : (keys a).length = Nat.card a.V + a.dim * a.dim * a.p := by
  rw [keys,List.length_map,size]

end QIso.AxisLift

