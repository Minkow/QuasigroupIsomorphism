import Quasigroup.BatchSliceOptions

/-! Given independent lists for the coordinates, choose one value from each list. Failure means at least one list is empty, even if the coordinate type itself is empty. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSlice
open Equiv Glue Glue.Active Glue.Active.System
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 10500

variable (points : List I) (ep : ∀ i, i ∈ points) (W : ∀ i, List (K i))

def first (W : ∀ i, List (K i)) : ∀ i, K i :=
  fun i => (W i).head?.getD 1

def choose : Option (∀ i, K i) :=
  if points.all (fun i => !(W i).isEmpty) then some (first W) else none

include ep in
theorem chosen {x : ∀ i, K i} (e : choose points W = some x) : ∀ i, x i ∈ W i := by
  unfold choose at e
  split at e
  · rename_i b
    obtain rfl := Option.some.inj e
    intro i
    have yes := List.all_eq_true.mp b i (ep i)
    unfold first
    cases h : W i with
    | nil => simp [h] at yes
    | cons => simp
  contradiction

include ep in
theorem empty_iff : choose points W = none ↔ ¬ ∃ x : ∀ i, K i, ∀ i, x i ∈ W i := by
  constructor
  · rintro e ⟨x,t⟩
    have b : points.all (fun i => !(W i).isEmpty) = true := by
      apply List.all_eq_true.mpr
      intro i _
      have u := t i
      cases h : W i with
      | nil => simp [h] at u
      | cons => rfl
    simp [choose,b] at e
  intro f
  cases h : choose points W with
  | none => rfl
  | some x => exact False.elim (f ⟨x,chosen points ep W h⟩)

end QIso.BatchSlice

