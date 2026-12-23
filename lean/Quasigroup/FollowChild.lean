import Quasigroup.FollowMembers
import Quasigroup.FollowCarry
import Quasigroup.FollowRefresh

/-! The two geometric forks spend different resources. Only the joint fork appends an axis, including when the old and new marks intersect. -/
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
open Carry
variable {l : List Axis.{u}} {b : ℝ}
variable (ambient : Fintype.card α ≤ n)
  (ok : Certified V.sheet l (((z^6:ℕ):ℝ)*Real.logb 2 n))

include ambient ok

theorem child_pair (w : 0 < z) (W : Chart p n z) (x y : ↥W.U.extension)
    (h : Stage.LargePair W.U x y) {U}
    (m : U ∈ (V.pair W x y h ambient).branches) :
    Certified U.sheet l (((z^6:ℕ):ℝ)*Real.logb 2 n) := by
  unfold pair at m
  split at m
  · obtain ⟨Z,_,u⟩ := List.mem_flatMap.mp (Fork.cap_mem m)
    obtain ⟨q,_,v⟩ := List.mem_flatMap.mp u
    unfold fromPoints menu at v
    split at v
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp v
      exact V.absorb_ok ambient (pow_pos w _) ok _ _ _ _ _ _
    exact (List.not_mem_nil v).elim
  exact (List.not_mem_nil m).elim

theorem child_joint (W : Chart p n z) (tight : Stage.BoundedBlocks W.U) {U}
    (m : U ∈ (V.joint W tight).branches) :
    Certified U.sheet (axis W::l) (((z^6:ℕ):ℝ)*Real.logb 2 n) := by
  unfold joint at m
  split at m
  · obtain ⟨Z,_,rfl⟩ := List.mem_map.mp (Fork.cap_mem m)
    exact V.carries W _ Z tight ambient ok
  exact (List.not_mem_nil m).elim

end View

end QIso.Follow

