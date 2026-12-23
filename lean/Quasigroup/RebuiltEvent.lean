import Quasigroup.RebuiltSmall
import Quasigroup.RebuiltOther
import Quasigroup.RebuiltPair

/-! All seven source events use the new pipeline. The joint event uses the expanded register budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Equiv Finset Follow Agenda Geometry Carry KnownBoard KnownSweep PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17400
set_option synthInstance.maxHeartbeats 310000
variable (law : Laws.{u} c) (w : FibreScale.Ready n c ε)
    (b : Agenda.Setup α n (tableZ n ε) s)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
variable (e : Event n (tableZ n ε) C D k) (V : View C Q) 
    (cert : PointCode.Record V.sheet l (Follow.price n (tableZ n ε)))
    (nextRoom : Carry.volume (nextAxes e l) ≤ 2*Real.logb 2 n)

def request : Batch D Q l n c ε := by
  cases e with
  | start => exact Batch.one V.start
  | pop => exact Batch.one V.pop
  | single _ _ i => exact single law w.core b room V cert i
  | rapid _ _ T => exact rapid law w.core b room V cert T
  | gap _ _ F => exact gap V F
  | pair _ _ W x y => exact pair law w.core b room V cert W x y
  | joint _ _ W small => exact joint V W small law w b.ambient nextRoom cert rfl

theorem request_fits : (request law w b room e V cert nextRoom).Fits (Tally.request e V) := by
  cases e with
  | start => exact Batch.one_fits _
  | pop => exact Batch.one_fits _
  | single _ _ i => exact single_fits law w.core b room V cert i
  | rapid _ _ T h => exact rapid_fits law w.core b room V cert T h
  | gap _ _ F => exact gap_fits V F
  | pair _ _ W x y => exact pair_fits law w.core b room V cert W x y
  | joint _ _ W small => exact joint_fits V W small law w b.ambient nextRoom cert rfl

theorem released : List.Forall₂ Replaces ((request law w b room e V cert nextRoom).release k)
    (respond b.ambient e V).branches := by
  rw [← Tally.release e V b.ambient]
  exact (request_fits law w b room e V cert nextRoom).released k

theorem price_bound : (request law w b room e V cert nextRoom).fee ≤ Tally.allowance n (tableZ n ε) :=
  (request_fits law w b room e V cert nextRoom).bounded
    (Tally.good b e V cert.good.forget (by rw [b.d_eq]; exact room))

end QIso.Rebuilt

