import Quasigroup.FibreLinkBudget
import Quasigroup.BatchBookLookup

/-! At a pivot, locate a source and a target in the two original lists. Their comparison does not require constructing arbitrary representatives of quotient classes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
namespace Matrix.Anchors
variable [Finite I] [Finite J] {R : Matrix G I J} (a : R.Anchors)
    [DecidableEq a.relation.Class] (T : Query G I J)

def source (x : a.relation.Class) :=
  (BatchSlice.list I).find? fun i => decide (a.relation.tag 1 (.inl i) = x)

def target (x : a.relation.Class) :=
  (BatchSlice.list J).find? fun j => decide (a.relation.tag 1 (.inr j) = x)

omit [Finite J] in
theorem origin {x : a.relation.Class} (m : x ∈ a.relation.names (left I J)) :
    ∃ i, a.source x = some i ∧ a.relation.tag 1 (.inl i) = x := by
  obtain ⟨t,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,v,rfl⟩ := List.mem_map.mp u
  let q := a.source (a.relation.tag 1 (.inl i))
  have h : q.isSome = true := List.find?_isSome.mpr ⟨i,v,decide_eq_true rfl⟩
  have k : a.source (a.relation.tag 1 (.inl i)) = some (q.get h) := (Option.some_get _).symm
  unfold source at k
  have e := List.find?_some k
  exact ⟨_,k,of_decide_eq_true e⟩

omit [Finite I] in
theorem destination {y : a.relation.Class} (m : y ∈ a.relation.names (right I J)) :
    ∃ j, a.target y = some j ∧ a.relation.tag 1 (.inr j) = y := by
  obtain ⟨t,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,v,rfl⟩ := List.mem_map.mp u
  let q := a.target (a.relation.tag 1 (.inr j))
  have h : q.isSome = true := List.find?_isSome.mpr ⟨j,v,decide_eq_true rfl⟩
  have k : a.target (a.relation.tag 1 (.inr j)) = some (q.get h) := (Option.some_get _).symm
  unfold target at k
  have e := List.find?_some k
  exact ⟨_,k,of_decide_eq_true e⟩

def entry (r : G) (S : List G) (x y : a.relation.Class) : State G :=
  match a.source x, a.target y with
  | some i, some j => T r S i j
  | _, _ => none

theorem entry_ok (h : R.Sound T) (r : G) (S : List G)
    (x : a.relation.Class) (u : x ∈ a.relation.names (left I J))
    (y : a.relation.Class) (v : y ∈ a.relation.names (right I J)) :
    (reply (a.entry T r S x y)).Correct (point r S x y).accepts := by
  obtain ⟨i,w,e⟩ := a.origin u
  obtain ⟨j,z,f⟩ := a.destination v
  rw [entry,w,z,←e,←f]
  intro g
  exact (and_congr Iff.rfl ((a.relation.original g (.inl i) (.inr j)).trans
    (a.cross i j g))).trans (h r S i j g)

end Matrix.Anchors

end QIso.FibreLink

