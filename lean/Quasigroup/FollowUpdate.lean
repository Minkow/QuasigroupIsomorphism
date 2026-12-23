import Quasigroup.FollowChild

/-! Actual propagation of the cover for all seven instructions. The axis list depends only on the source event, before selecting a target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Carry
variable {l : List Axis.{u}}

def nextAxes : {C D : Config P} → {k : ℕ} → Event n z C D k → List Axis.{u} → List Axis.{u}
  | _,_,_,.joint _ _ W _,l => View.axis W::l
  | _,_,_,_,l => l

theorem add_cost (e : Event n z C D k) (l : List Axis.{u}) :
    volume (nextAxes e l) = e.retained + volume l ∧
      ((nextAxes e l).length:ℝ) = e.keeps + (l.length:ℝ) ∧
      fields (nextAxes e l) = e.fieldBits + fields l := by
  cases e <;> simp [nextAxes,Event.retained,Event.keeps,Event.fieldBits,volume,fields,
    View.axis,add_comm]

abbrev price (n z : ℕ) := ((z^6:ℕ):ℝ)*Real.logb 2 n

theorem update (ambient : Fintype.card α ≤ n) (w : 0 < z) (e : Event n z C D k)
    {V : View C Q} (ok : Certified V.sheet l (price n z)) {U : View D Q}
    (m : U ∈ (respond ambient e V).branches) :
    Certified U.sheet (nextAxes e l) (price n z) := by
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
    exact V.one_ok ambient (pow_pos w 6) ok i j
  | rapid p L T _ =>
    change U ∈ (V.rapid T).branches at m
    unfold View.rapid at m
    obtain ⟨j,rfl⟩ := Fork.index_mem m
    exact V.tuple_ok ambient (pow_pos w 6) ok T j
  | gap p L F =>
    change U ∈ (V.gap F).branches at m
    unfold View.gap at m
    split at m
    · obtain ⟨j,rfl⟩ := Fork.index_mem m
      exact V.retagged ok _ _
    exact (List.not_mem_nil m).elim
  | pair p L W x y t => exact V.child_pair ambient ok w W x y t m
  | joint p L W small => exact V.child_joint ambient ok W small m

end QIso.Follow

