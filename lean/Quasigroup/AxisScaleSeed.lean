import Quasigroup.AxisScaleRestricted

/-! Generate only a subcover of the pulled-back joint group. Use the cached lift records for both its cost and its generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Clifford PrimeCuts
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 24700
set_option synthInstance.maxHeartbeats 465000

open Carry Factors KnownBoard FibreScale
variable (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε^6)
    {G O : Type u} [Group G] [Group O] [Finite G] [Finite O] {l : List Axis.{u}}
    (p : WideBoard.Model O l n c ε) (π : G →* O)
    (q : Bound π n k 0)

open Short FibreAction
variable (law : KnownBoard.Laws.{u} c) (A : Board G) (based : A.Based)
    (S : List G) (gen : groupOf S = ⊤)

def seed : AxisLift.Prepared G l (enlarge n ε) c (tune ε) := by
  letI := A.action
  let a := model w top p π (q.paid (by decide))
  exact AxisLift.supply l A.labels.entries (A.base based) S gen a.cover a.size a.mass
    a.probe a.test w.lifted.core.toWindow law a.room

theorem seed_le : (seed w top p π q law A based S gen).joint.cover.joint ≤
    (p.cover.pull π).joint := by
  letI := A.action
  let a := model w top p π (q.paid (by decide))
  let V := A.labels.entries
  let R := AxisLift.records l V S a.probe w.lifted.core.toWindow law a.room
  change groupOf (R.map Prod.fst) ≤ a.cover.joint
  unfold R
  rw [AxisLift.firstProjection]
  exact restrict_le a.cover (AxisLift.thin V S) (AxisLift.thin_all V (A.base based) S gen)
    (fun g => AxisLift.pick l (a.probe g) w.lifted.core.toWindow law a.room)
    (fun g _ => AxisLift.valid w.lifted.core.toWindow law a.room a.cover a.probe a.test g)

theorem seed_size :
    Nat.card (seed w top p π q law A based S gen).joint.cover.joint ≤
      2^(tableZ n ε ^ 8 * costLog n ^ 2) :=
  restricted w top p π q _ (seed_le w top p π q law A based S gen)

end QIso.AxisScale

