import Quasigroup.BatchVisitSheet
import Quasigroup.NameVisitAction

/-! The actual call on a source and target chart uses the room remaining after adjoining this axis. A failed candidate still owns its full comparison trace. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchVisit
open Equiv Finset Follow Agenda Geometry Carry KnownBoard PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 6700000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 510000
open Geometry.ZScale
variable (law : Laws.{u} c) (w : FibreScale.Ready n c ε) (ambient : Fintype.card α ≤ n)
    (V : View (pos H (p::L)) Q) (W : Chart p n z)
    (h : ReadyFor (H.scope p.mark) V.localStage z)
    (tight : Stage.BoundedBlocks W.U) (Z : V.Layouts h)
    (room : Carry.volume (View.axis W :: l) ≤ 2*Real.logb 2 n)
    (t : PointCode.Record V.sheet l (Follow.price n (tableZ n ε))) (eq : z = tableZ n ε)

def compare :=
  let a := View.incoming W
  let b := V.outgoing h Z
  let old := NameSeed.load a b V.sheet
  let req := NameSeed.inspect (v := View.axis W)
    ((Fintype.card_le_of_injective a.i a.i.injective).trans ambient)
    ((Fintype.card_le_of_injective b.i b.i.injective).trans ambient)
    (NameVisit.space ambient W) w.toReady law old
  build (v := View.axis W) a b V.sheet w law ambient room t (H.contains _)
    (mark H V.stage W.picked (V.up Z.names)) (V.command W h Z)
    (View.thin W tight) (View.cap W) (by rw [eq]) (V.recognized W h Z) (PrimeCuts.log_monotone ambient) req

def result := NameVisit.display V W h Z (compare law w ambient V W h tight Z room t eq)

theorem same (g : Perm α) :
    g ∈ (result law w ambient V W h tight Z room t eq).sheet.data.read.accepts ↔
      g ∈ (V.adjoin W h tight Z).sheet.data.read.accepts := by
  change g ∈ (compare law w ambient V W h tight Z room t eq).out.data.read.accepts ↔ _
  rw [(compare law w ambient V W h tight Z room t eq).read,V.read_joint]
  rfl

theorem nodes : (compare law w ambient V W h tight Z room t eq).nodes ≤
    3 + 6*((n+1)*z^6*n) := by
  refine (compare law w ambient V W h tight Z room t eq).limited.trans ?_
  have u := (Fintype.card_le_of_injective (View.incoming W).i
    (View.incoming W).i.injective).trans ambient
  have v := (Nat.log2_le_self _).trans ambient
  gcongr

end QIso.BatchVisit

