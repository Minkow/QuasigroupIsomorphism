import Quasigroup.RebuiltBatch
import Quasigroup.BatchVisitCase

/-! The joint event solves the profile and singleton comparison on every proposed chart. The per-proposal charge also covers the comparisons made before a rejection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Equiv Finset Follow Agenda Geometry Carry KnownBoard KnownSweep PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 6700000
set_option synthInstance.maxSize 22500
set_option synthInstance.maxHeartbeats 530000

variable (V : View (pos H (p::L)) Q) (F : Drop p z)

def gap : Batch (revise p L F.small) Q l n c ε :=
  if h : V.localStage.Slow z then
    ⟨Tally.assignments V F,(V.smallerTargets F h).toList.map
      (fun B => Item.plain (V.retag F.small (V.up B)) 0)⟩
  else Batch.empty

theorem gap_fits : (gap (l := l) (n := n) (c := c) (ε := ε) V F).Fits (Tally.gap V F) := by
  rw [gap,Tally.gap]
  split
  next h =>
    exact ⟨rfl,along (V.smallerTargets F h).toList _ _
      (fun B => Item.fits_plain (V.retag F.small (V.up B)) 0)⟩
  exact Batch.empty_fits

variable (W : Chart p n z) (tight : Stage.BoundedBlocks W.U)

variable (law : Laws.{u} c) (w : FibreScale.Ready n c ε) (ambient : Fintype.card α ≤ n)
    (room : Carry.volume (View.axis W :: l) ≤ 2*Real.logb 2 n)
    (cert : PointCode.Record V.sheet l (Follow.price n (tableZ n ε))) (eq : z = tableZ n ε)
    (h : ReadyFor (H.scope p.mark) V.localStage z) (Z : V.Layouts h)

def jointItem : Item (enlarged H (p::L) W.picked) Q l n c ε :=
  let y := BatchVisit.compare law w ambient V W h tight Z room cert eq
  ⟨NameVisit.display V W h Z y,Book.empty,y.nodes,⟨y.names,y.paid⟩⟩

theorem jointItem_fits :
    (jointItem (l := l) V W tight law w ambient room cert eq h Z).Fits (Tally.join V W h tight Z) := by
  refine ⟨⟨rfl,fun valid => valid.same (fun g p =>
    (BatchVisit.same law w ambient V W h tight Z room cert eq g).mp p)⟩,?_⟩
  intro _
  have a := BatchVisit.nodes law w ambient V W h tight Z room cert eq
  dsimp only [Item.charge,jointItem,Book.empty,List.length_nil,Tally.load]
  have u : 3+6*((n+1)*z^6*n) = 3+6*((n+1)*(tableZ n ε)^6*n) := by rw [eq]
  omega

def joint : Batch (enlarged H (p::L) W.picked) Q l n c ε :=
  if p : ReadyFor (H.scope p.mark) V.localStage z then
    ⟨(V.pool z).card,(V.charts W p).map (jointItem V W tight law w ambient room cert eq p)⟩
  else Batch.empty

theorem joint_fits :
    (joint (l := l) V W tight law w ambient room cert eq).Fits (Tally.joint V W tight) := by
  rw [joint,Tally.joint]
  split
  next h =>
    exact ⟨rfl,along (V.charts W h) _ _
      (fun Z => jointItem_fits V W tight law w ambient room cert eq h Z)⟩
  exact Batch.empty_fits

end QIso.Rebuilt

