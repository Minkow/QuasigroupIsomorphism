import Quasigroup.SourcePlanScan

/-! The test uses formal lengths, even when a tuple repeats entries or a trace element lies in the existing set. Only after a failure may one charge distinct names. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Geometry.Probe Geometry.Prefix Geometry.Updates
variable {X : Type u} [DecidableEq X] [Fintype X]
  {A : Finset X} {b s k C : ℕ} {z : X} {t : X → X → Finset X}

def charge : Recipe A b C → ℕ
  | .output S => S.card
  | .trace S _ => S.card+1
  | .terminal d => params d.1+d.2.2.length

def tested (s : ℕ) : Recipe A b C → Prop
  | .output S => S.card ≤ s
  | .trace S _ => S.card < s
  | .terminal d => d.2.1.length = params d.1 ∧ d.2.2.length < arityV d.1

def testedDec (s : ℕ) (D : Recipe A b C) : Decidable (tested s D) := by
  cases D <;> unfold tested <;> infer_instance

omit [Fintype X] in
theorem support_bound (fit : b+3 ≤ s) {D : Recipe A b C} (h : tested s D) :
    D.support.card ≤ charge D ∧ charge D ≤ s := by
  cases D with
  | output S => exact ⟨le_rfl,h⟩
  | trace S x => exact ⟨card_insert_le x S,h⟩
  | terminal d =>
    obtain ⟨p,l⟩ := h
    exact ⟨card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add (d.2.1.toFinset_card_le.trans_eq p) d.2.2.toFinset_card_le)),
      (Nat.add_le_add_left l.le _).trans ((arity _).trans fit)⟩

theorem in_menu (fit : b+3 ≤ s) {D : Recipe A b C} (h : tested s D) : D ∈ menu A b C s := by
  unfold menu
  cases D with
  | output S =>
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (row h)))
  | trace S x =>
    change S.card < s at h
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(S,x),List.mem_product.mpr ⟨row h.le,mem_toList.mpr (mem_univ _)⟩,rfl⟩))
  | terminal d =>
    change d.2.1.length = params d.1 ∧ d.2.2.length < arityV d.1 at h
    have le := (arity d.1).trans fit
    refine List.mem_append_right _ (List.mem_map.mpr ⟨d,mem_toList.mpr ?_,rfl⟩)
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨in_pool (by omega) (subset_univ _),in_pool (by omega) (subset_univ _)⟩⟩

end QIso.SourcePlan

