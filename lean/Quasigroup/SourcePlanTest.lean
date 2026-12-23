import Quasigroup.SourcePlanFormat

/-! Identify the three numerical tests in one row of the scan with the three clauses in the pass condition. -/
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

def bad (k s i : ℕ) (z : X) (t : X → X → Finset X) (D : Recipe A b C) :=
  tested s D ∧ ¬Gap A.card C (charge D) (D.read k s i z t).card

def badDec (k s i : ℕ) (z : X) (t : X → X → Finset X) (D : Recipe A b C) :
    Decidable (bad k s i z t D) := by
  letI := testedDec s D
  unfold bad Gap
  infer_instance

variable {i : ℕ}

theorem pass (fit : b+3 ≤ s) :
    (tests A k b C s).Pass C s z t i ↔
      ∀ D ∈ menu A b C s, ¬bad k s i z t D := by
  constructor
  · rintro ⟨u,v,w⟩ D _ ⟨h,f⟩
    apply f
    cases D with
    | output S =>
      rw [Recipe.read,Recipe.data,Updates.step]
      exact u S h
    | trace S x => exact v S h x
    | terminal d =>
      rw [Recipe.read,card_image_of_injective _ Subtype.val_injective]
      exact w d h.1 h.2
  intro all
  have e (D : Recipe A b C) (h : tested s D) :
      Gap A.card C (charge D) (D.read k s i z t).card :=
    of_not_not fun r => all D (in_menu fit h) ⟨h,r⟩
  refine ⟨?_,fun S a x => e (.trace S x) a,?_⟩
  · intro S a
    have ok := e (.output S) a
    rw [Recipe.read,Recipe.data,Updates.step] at ok
    exact ok
  intro d h l
  have ok := e (.terminal d) ⟨h,l⟩
  rw [Recipe.read,card_image_of_injective _ Subtype.val_injective] at ok
  exact ok

def failureOf (hc : 0 < C) (fit : b+3 ≤ s) (hi : i < Fintype.card X^(s+2))
    (D : Recipe A b C) (h : bad k s i z t D) : Failure A k b C s z t :=
  let u := support_bound fit h.1
  ⟨i,hi,D,u.1.trans u.2,reduce_gap hc u.1 h.2⟩

end QIso.SourcePlan

