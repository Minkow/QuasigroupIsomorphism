import Quasigroup.FollowCommit
import Quasigroup.OutlineNewCap
import Quasigroup.AxisLiftProfile

/-! The witness group at a genuine joint child appends exactly the selected space. It acts faithfully on the enlarged subtable together with the retained linear registers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
namespace View
variable {g : Perm α}
variable (V : View (pos H (p::L)) Q)
open Geometry.ZScale Outline
variable (W : Chart p n z) (c : ReadyFor (H.scope p.mark) V.localStage z)
variable (Z : V.Layouts c) (tight : Stage.BoundedBlocks W.U)
open Carry
variable {l : List Axis.{u}}

def axis : Axis.{u} where
  V := W.U.selected.V
  p := W.U.prime
  prime := W.U.hp
  exponent := W.U.selected.exponent

theorem read_joint :
    (V.adjoin W c tight Z).sheet.data.read.accepts =
      (V.grow W.picked (V.up Z.names) (V.command W c Z)).sheet.rule.accepts :=
  (incoming W).stored (V.outgoing c Z) V.sheet (H.contains _)
    (mark H V.stage W.picked (V.up Z.names)) (V.command W c Z)
    (thin W tight) (cap W) (V.recognized W c Z)

theorem from_joint :
    (V.adjoin W c tight Z).sheet.data.read.accepts ⊆ V.sheet.data.read.accepts :=
  (V.read_joint W c Z tight).subset.trans (V.read_old _ _ _)

theorem paired :
    (incoming W).Proved (V.outgoing c Z) (V.adjoin W c tight Z).sheet := by
  intro f m
  have t := (V.read_joint W c Z tight).subset m
  have h := (V.sheet.advance_read (expand H W.picked)
    (expand V.stage (V.up Z.names)) (H.contains _)
    (mark H V.stage W.picked (V.up Z.names)) (V.command W c Z) f).mp t
  exact (V.recognized W c Z _).mp h.1.2

theorem carries (ambient : Fintype.card α ≤ n)
    (ok : Certified V.sheet l (((z^6:ℕ):ℝ)*Real.logb 2 n)) :
    Certified (V.adjoin W c tight Z).sheet (axis W::l) (((z^6:ℕ):ℝ)*Real.logb 2 n) := by
  intro y
  have le := V.from_joint W c Z tight
  obtain ⟨x⟩ := nonempty_hit _ _ (le y.base)
  obtain ⟨D,m,enc⟩ := ok x
  have u := V.paired W c Z tight
  exact ⟨D.adjoin (x.prev y le) ((incoming W).witness (V.outgoing c Z) y u),
    (incoming W).keep_cap (V.outgoing c Z) y x le u (thin W tight) ambient D m,
    AxisLift.Encoded.adjoin (axis W) (x.prev y le) enc
      (AxisLift.witness (axis W) (incoming W) (V.outgoing c Z) y u)⟩

end View

end QIso.Follow

