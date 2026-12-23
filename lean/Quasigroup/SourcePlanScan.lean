import Quasigroup.FailedProbe

/-! Search a specific list. The negative case retains the universal statement only on that list. -/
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

inductive Result {Y : Type u} (P : Y → Prop) (L : List Y) where
  | hit (x : Y) (hx : x ∈ L) (ok : P x)
  | miss (none : ∀ x ∈ L, ¬P x)

def scan {Y : Type u} (P : Y → Prop) [DecidablePred P] (L : List Y) : Result P L := by
  cases eq : L.find? (fun y => decide (P y)) with
  | some y =>
    have ok := List.find?_some eq
    exact .hit y (List.mem_of_find?_eq_some eq) (of_decide_eq_true ok)
  | none =>
    exact .miss (fun x hx h => (List.find?_eq_none.mp eq x hx) (decide_eq_true h))

def rows (X : Type u) [Fintype X] [DecidableEq X] (s : ℕ) :=
  (lists (univ : Finset X) s).toList.map List.toFinset

def menu (A : Finset X) (b C s : ℕ) : List (Recipe A b C) :=
  ((rows X s).map Recipe.output ++
    ((rows X s).product (univ : Finset X).toList).map (fun y => Recipe.trace y.1 y.2)) ++
    (Catalogue.sources A univ s (Kind b C)).toList.map Recipe.terminal

theorem listed {Y : Type u} [Fintype Y] [DecidableEq Y] {v : List Y} (fit : v.length ≤ s) :
    v ∈ lists univ s := by
  induction s generalizing v with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : v.length = 0)]
    exact mem_singleton_self _
  | succ s ih =>
    cases v with
    | nil => exact mem_insert_self _ _
    | cons x v =>
      rw [List.length_cons] at fit
      exact mem_insert_of_mem (mem_image.mpr ⟨(x,v),mem_product.mpr
        ⟨mem_univ _,ih (Nat.le_of_succ_le_succ fit)⟩,rfl⟩)

theorem row {S : Finset X} (fit : S.card ≤ s) : S ∈ rows X s :=
  List.mem_map.mpr ⟨S.toList,mem_toList.mpr (listed (by rwa [length_toList])),toList_toFinset _⟩

end QIso.SourcePlan

