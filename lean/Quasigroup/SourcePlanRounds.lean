import Quasigroup.SourcePlanTest

/-! One bounded list of rounds and tests. A positive result proves all the prescribed tests. A failure records the actual offending expression and the round. -/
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

abbrev Index (A : Finset X) (b C s : ℕ) :=
  Fin (Fintype.card X^(s+2)) × Recipe A b C

def schedule (A : Finset X) (b C s : ℕ) : List (Index A b C s) :=
  (List.finRange _).product (menu A b C s)

inductive Verdict (A : Finset X) (k b C s : ℕ) (z : X) (t : X → X → Finset X) where
  | good (ok : Checks A k b C s z t (neutral A b C))
  | failed (F : Failure A k b C s z t) (no : ¬Checks A k b C s z t (neutral A b C))

def examine (A : Finset X) (k b C s : ℕ) (z : X) (t : X → X → Finset X)
    (hc : 0 < C) (fit : b+3 ≤ s) : Verdict A k b C s z t := by
  let P := fun x : Index A b C s => bad k s x.1.val z t x.2
  letI : DecidablePred P := fun x => badDec k s x.1.val z t x.2
  cases scan P (schedule A b C s) with
  | hit x hx h =>
    refine .failed (failureOf hc fit x.1.isLt x.2 h) ?_
    intro ok
    exact (pass fit).mp (ok x.1.val x.1.isLt) x.2 (List.mem_product.mp hx).2 h
  | miss h =>
    refine .good fun i hi => (pass fit).mpr ?_
    intro D hd
    exact h (⟨i,hi⟩,D) (List.mem_product.mpr ⟨List.mem_finRange _,hd⟩)

end QIso.SourcePlan

