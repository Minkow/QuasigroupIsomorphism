import Quasigroup.PointCodeRetain

/-! The new columns for a joint event are determined before any target layout is chosen. The two geometric branches have different effects on the record. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Agenda Finset
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
  {d : Data α l} {b : ℝ}
variable (V : View (pos H (p::L)) Q)

open Follow.View Geometry.ZScale

def newLayer (W : Chart p n z) : Layer α (View.axis W) :=
  material (a := View.axis W) (View.incoming W)

variable (ambient : Fintype.card α ≤ n)
  (ok : Saved V.sheet d (Follow.price n z))

include ambient ok

theorem carries (W : Chart p n z) (c : ReadyFor (H.scope p.mark) V.localStage z)
    (Z : V.Layouts c) (tight : Stage.BoundedBlocks W.U) :
    Saved (V.adjoin W c tight Z).sheet (extend d (newLayer W)) (Follow.price n z) := by
  have le := V.from_joint W c Z tight
  have u := V.paired W c Z tight
  exact PointCode.append (a := View.axis W) (incoming W) (V.outgoing c Z) ok u le
    (fun x y D m => (incoming W).keep_cap (V.outgoing c Z) y x le u (thin W tight) ambient D m)

theorem child_pair (w : 0 < z) (W : Chart p n z) (x y : ↥W.U.extension)
    (h : Stage.LargePair W.U x y) {U}
    (m : U ∈ (V.pair W x y h ambient).branches) :
    Saved U.sheet d (Follow.price n z) := by
  unfold View.pair at m
  split at m
  · obtain ⟨Z,_,u⟩ := List.mem_flatMap.mp (Fork.cap_mem m)
    obtain ⟨q,_,v⟩ := List.mem_flatMap.mp u
    unfold View.fromPoints View.menu at v
    split at v
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp v
      exact PointCode.guided V ambient (pow_pos w 6) ok (V.pairGuide _ _ _ _ _ _)
    exact (List.not_mem_nil v).elim
  exact (List.not_mem_nil m).elim

theorem child_joint (W : Chart p n z) (tight : Stage.BoundedBlocks W.U) {U}
    (m : U ∈ (V.joint W tight).branches) :
    Saved U.sheet (extend d (newLayer W)) (Follow.price n z) := by
  unfold View.joint at m
  split at m
  · obtain ⟨Z,_,rfl⟩ := List.mem_map.mp (Fork.cap_mem m)
    exact carries V ambient ok W _ Z tight
  exact (List.not_mem_nil m).elim

end QIso.PointCode

