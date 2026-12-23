import Quasigroup.NameSeedProduct
import Quasigroup.FollowCarry

/-! One call on the actual source and target charts. The bound for the new axis is obtained from this particular chart's growth. -/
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

include ambient in
theorem space :
    Entropy.Window.logOrder (View.axis W).V ≤ 2 * Real.logb 2 n := by
  apply W.space.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←W.gain]
  exact (sub_le_self _ (logCount_nonneg _)).trans
    (logCount_mono ((card_le_univ _).trans ambient))

def compare :=
  let a := View.incoming W
  let b := V.outgoing h Z
  let old := NameSeed.load a b V.sheet
  let req := NameSeed.inspect (v := View.axis W)
    ((Fintype.card_le_of_injective a.i a.i.injective).trans ambient)
    ((Fintype.card_le_of_injective b.i b.i.injective).trans ambient)
    (space ambient W) w law old
  NameSeed.build a b V.sheet (H.contains _) (mark H V.stage W.picked (V.up Z.names))
    (V.command W h Z) (View.thin W tight) (View.cap W) (V.recognized W h Z)
    req.data req.cost req.paid

end QIso.NameVisit

