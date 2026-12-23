import Quasigroup.PointCodeJoint

/-! All seven events now carry their source data through the outer search. Only the joint event appends a layer, and that layer is the same on every live target branch. -/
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

def step (e : Event n z C D k) (d : Data α l) : Data α (nextAxes e l) := by
  cases e with
  | joint _ _ W _ => exact extend d (newLayer W)
  | _ => exact d

theorem update (ambient : Fintype.card α ≤ n) (w : 0 < z) (e : Event n z C D k)
    {V : View C Q} (ok : Saved V.sheet d (price n z)) {U : View D Q}
    (m : U ∈ (respond ambient e V).branches) :
    Saved U.sheet (step e d) (price n z) := by
  cases e with
  | start H _ =>
    obtain rfl : U = V.start := List.mem_singleton.mp m
    exact ok
  | pop p L _ =>
    obtain rfl : U = V.pop := List.mem_singleton.mp m
    exact ok
  | single p L i a _ =>
    change U ∈ (V.single i a).branches at m
    unfold View.single at m
    obtain ⟨j,rfl⟩ := Fork.index_mem m
    exact guided V ambient (pow_pos w 6) ok (V.oneGuide i j)
  | rapid p L T _ =>
    change U ∈ (V.rapid T).branches at m
    unfold View.rapid at m
    obtain ⟨j,rfl⟩ := Fork.index_mem m
    exact guided V ambient (pow_pos w 6) ok (V.tupleGuide T j)
  | gap p L F =>
    change U ∈ (V.gap F).branches at m
    unfold View.gap at m
    split at m
    · obtain ⟨j,rfl⟩ := Fork.index_mem m
      exact retagged V ok _ _
    exact (List.not_mem_nil m).elim
  | pair p L W x y t => exact child_pair V ambient ok w W x y t m
  | joint p L W small => exact child_joint V ambient ok W small m


end QIso.PointCode

