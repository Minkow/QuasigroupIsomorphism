import Quasigroup.RebuiltRelation

/-! Construct the child directly from the new ordinary extension and its work ledger. Reference children occur in proof positions only. -/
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
variable (law : Laws.{u} c) (w : Room n c ε)
    (b : Agenda.Setup α n (tableZ n ε) s)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
variable (V : View (pos H (p::L)) Q) (cert : PointCode.Record V.sheet l (Follow.price n (tableZ n ε)))

variable {I : Type v} {A : Finset H.Orbits} {B : Finset V.stage.Orbits} {a : Ink α}
  (d : Guide H V.stage A B a I)

def named : Item (enlarged H (p::L) A) Q l n c ε :=
  let r := KnownSweep.finish law w b.ambient room d V.sheet cert
  let next : View (enlarged H (p::L) A) Q := {
    stage := Agenda.expand V.stage B
    marks := refreshed V.stage B V.marks
    rule := V.rule.meet ((mark H V.stage A B).toGuard.meet a.toGuard)
    sheet := r.sheet
    exact f := ((V.guided d).exact f).trans
      (finish_permits law w b.ambient room d V.sheet cert f).symm
    located := (V.guided d).located }
  ⟨next,r.book,0,BatchVisit.empty⟩

theorem named_replaces : Replaces (named law w b room V cert d).view (V.guided d) :=
  ⟨rfl,fun ready => ready.same
    (fun f h => ((KnownSweep.finish law w b.ambient room d V.sheet cert).same f).mp h)⟩

theorem named_fits (len : d.list.length ≤ n) :
    (named law w b room V cert d).Fits (Tally.named V d) := by
  refine ⟨?_,fun _ => ?_⟩
  · rw [Tally.erase_named]
    exact named_replaces law w b room V cert d
  obtain ⟨x,y⟩ := finish_count law w b.ambient room d V.sheet cert
  have m := x.trans (Nat.mul_le_mul_right n len)
  have q := y.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 2)
  dsimp only [Item.charge,named,Tally.load]
  omega

end QIso.Rebuilt

