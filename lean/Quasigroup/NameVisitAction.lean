import Quasigroup.NameVisitCase

/-! Construct the joint child with the new result. Its representation may differ from the reference view, while membership and the saved source record are unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameVisit
open Equiv Finset Follow Agenda Geometry Carry KnownBoard PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 6700000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 510000
open Geometry.ZScale
variable (law : Laws.{u} c) (w : NameBoard.Ready n c ε) (ambient : Fintype.card α ≤ n)
    (V : View (pos H (p::L)) Q) (W : Chart p n z)
    (h : ReadyFor (H.scope p.mark) V.localStage z)
    (tight : Stage.BoundedBlocks W.U) (Z : V.Layouts h)

def display {r : ℕ}
    (u : NameSeed.Product V.sheet (expand H W.picked) (expand V.stage (V.up Z.names))
      (H.contains _) (mark H V.stage W.picked (V.up Z.names)) (V.command W h Z) r n c ε) :
    View (enlarged H (p::L) W.picked) Q where
  stage := expand V.stage (V.up Z.names)
  marks := refreshed V.stage (V.up Z.names) V.marks
  rule := V.rule.meet ((mark H V.stage W.picked (V.up Z.names)).toGuard.meet
    (V.command W h Z).toGuard)
  sheet := u.out
  exact g := ((V.grow W.picked (V.up Z.names) (V.command W h Z)).exact g).trans
    (u.permits g).symm
  located := (V.grow W.picked (V.up Z.names) (V.command W h Z)).located

def result := display V W h Z (compare law w ambient V W h tight Z)

theorem same (g : Perm α) :
    g ∈ (result law w ambient V W h tight Z).sheet.data.read.accepts ↔
      g ∈ (V.adjoin W h tight Z).sheet.data.read.accepts := by
  change g ∈ (compare law w ambient V W h tight Z).out.data.read.accepts ↔ _
  rw [(compare law w ambient V W h tight Z).read,V.read_joint]
  rfl

theorem nodes : (compare law w ambient V W h tight Z).nodes ≤
    3 + 6*((n+1)*z^6*n) := by
  refine (compare law w ambient V W h tight Z).limited.trans ?_
  have u := (Fintype.card_le_of_injective (View.incoming W).i
    (View.incoming W).i.injective).trans ambient
  have v := (Nat.log2_le_self _).trans ambient
  gcongr

end QIso.NameVisit

