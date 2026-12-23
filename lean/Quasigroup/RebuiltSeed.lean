import Quasigroup.RebuiltRelation

/-! The initial root also receives the newly computed sheet. Its cover takes the empty list of axes. -/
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

variable (P Q : Table α) (x y : α)

def root : Item (Agenda.initial P x) Q [] n c ε :=
  let r := KnownSweep.seed law w b.ambient P Q x y
  let child : View (Agenda.initial P x) Q := {
    stage := first Q y
    marks := []
    rule := (Guard.tables P Q).meet (Guard.point x y)
    sheet := r.sheet
    exact g := by
      refine ((View.seed P Q x y).exact g).trans ?_
      change (Sweep.boot P Q x y).permits g ↔ r.sheet.permits g
      rw [Sheet.permits,Sheet.permits,r.same]
      exact Iff.rfl
    located := (View.seed P Q x y).located }
  ⟨child,r.book,0,BatchVisit.empty⟩

theorem root_replaces : Replaces (root law w b P Q x y).view (View.seed P Q x y) :=
  ⟨rfl,fun ready => ready.same
    (fun f h => ((KnownSweep.seed law w b.ambient P Q x y).same f).mp h)⟩

def root_paid : PointCode.Record (root law w b P Q x y).view.sheet []
    (Follow.price n (tableZ n ε)) :=
  ⟨PointCode.empty α,(root_replaces law w b P Q x y).transfer
    (PointCode.Saved.seed (Carry.initial _ _ _ _ _))⟩

theorem root_fits : (root law w b P Q x y).Fits (Tally.seed P Q x y) := by
  refine ⟨?_,fun _ => ?_⟩
  · rw [Tally.seed_eq]
    exact root_replaces law w b P Q x y
  obtain ⟨e,f⟩ := seed_count law w b.ambient P Q x y
  have a := Nat.le_mul_of_pos_left (n+2) b.positive
  have j := Nat.le_mul_of_pos_left (n*(n+2)) b.positive
  dsimp only [Item.charge,root,Tally.load]
  omega

end QIso.Rebuilt

