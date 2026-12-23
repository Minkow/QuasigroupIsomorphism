import Quasigroup.SourcePlanSizes

/-! The full unfiltered list of recipe tests across all rounds has length at most n to the power 9s. No fixed-arity asymptotic is applied with a variable arity. -/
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

variable {n : ℕ}

omit [Fintype X] [DecidableEq X] in
theorem list_length {Y : Type v} (L : List X) (R : List Y) :
    (L.product R).length = L.length*R.length := List.length_product L R

theorem menu_le (hn : 2 ≤ n) (fit : b+3 ≤ s) (hs : s ≤ n) (hc : C ≤ n)
    (small : Fintype.card X ≤ n) : (menu A b C s).length ≤ n^(5*s+5) := by
  have pos : 0 < n := by omega
  have h : (rows X s).length ≤ n^(2*s) := rows_le hn small
  have r := h.trans (Nat.pow_le_pow_right pos (by omega : 2*s ≤ 5*s+3))
  have u : (rows X s).length * Fintype.card X ≤ n^(5*s+3) :=
    (Nat.mul_le_mul h small).trans ((pow_succ n (2*s)).symm.trans_le
      (Nat.pow_le_pow_right pos (by omega)))
  have bnd := catalogue_le (A := A) hn fit hs hc small
  simp only [menu,List.length_append,List.length_map,list_length,length_toList,card_univ]
  calc
    _ ≤ 3*n^(5*s+3) := by omega
    _ ≤ n^2*n^(5*s+3) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = n^(5*s+5) := by rw [← pow_add,show 2+(5*s+3) = 5*s+5 by omega]

theorem schedule_le (hn : 2 ≤ n) (fit : b+3 ≤ s) (hs : s ≤ n) (hc : C ≤ n)
    (small : Fintype.card X ≤ n) : (schedule A b C s).length ≤ n^(9*s) := by
  rw [schedule,list_length,List.length_finRange]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left small _) (menu_le hn fit hs hc small)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end QIso.SourcePlan

