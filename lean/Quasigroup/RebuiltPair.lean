import Quasigroup.RebuiltMenu

/-! For a large pair, preserve the order of ticket layouts, ordered point pairs, and all admissible assignments. Charge even empty menus at the setup stage. -/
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

variable (W : Chart p n z) (r : ReadyFor (H.scope p.mark) V.localStage z)
    (x y : ↥W.U.extension)

def paired (Z : V.Layouts r) (q : ↥Z.extension × ↥Z.extension) :=
  menu law w b room V cert (W.oneBlock x) (W.oneBlock y)
    (V.block r Z q.1) (V.block r Z q.2)
    (z^6) ((V.pointGuard W r Z x q.1).meet (V.pointGuard W r Z y q.2))

def layouts (Z : V.Layouts r) :=
  univ.toList.flatMap (paired law w b room V cert W r x y Z)

def proposals := (V.charts W r).flatMap (layouts law w b room V cert W r x y)

theorem proposals_fit : List.Forall₂ Item.Fits
    (proposals law w b room V cert W r x y) (Tally.proposals V W r x y) := by
  apply flatten (V.charts W r)
  intro Z
  apply flatten univ.toList
  intro q
  exact menu_fits law w b room V cert _ _ _ _ _ _

def pair : Batch (enlarged H (p::L) (W.both x y)) Q l n c ε :=
  if h : ReadyFor (H.scope p.mark) V.localStage z then
    ⟨(V.pool z).card + Tally.pairs V W h,proposals law w b room V cert W h x y⟩
  else Batch.empty

theorem pair_fits :
    (pair law w b room V cert W x y).Fits (Tally.pair V W x y) := by
  rw [pair,Tally.pair]
  split
  next r => exact ⟨rfl,proposals_fit law w b room V cert W r x y⟩
  exact Batch.empty_fits

end QIso.Rebuilt

