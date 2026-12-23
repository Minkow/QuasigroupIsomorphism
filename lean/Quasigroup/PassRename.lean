import Quasigroup.RoundRename

/-! All three gap tests, including rejected runs, commute with renaming. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Marked.Aligned
open Finset Prefix Probe Updates
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {A : Finset X} {B : Finset Y} {s k b C : ℕ}
    {w : Marked A B} {z : X} {z' : Y} {t : X → X → Finset X}
    {t' : Y → Y → Finset Y}
    (a : w.Aligned z z' t t') (fit : b+3 ≤ s)
include a fit

theorem pull (i : ℕ) (h : (tests B k b C s).Pass C s z' t' i) :
    (tests A k b C s).Pass C s z t i := by
  obtain ⟨one,two,three⟩ := h
  have r := a.run fit k C i
  refine ⟨?_,?_,?_⟩
  · intro S hs
    have e := one (S.image w.e) (card_image_le.trans hs)
    rw [← w.card,← a.step fit k C r S,card_image_of_injective _ w.e.injective,
      card_image_of_injective _ w.e.injective] at e
    exact e
  · intro S hs x
    have e := two (S.image w.e) (card_image_le.trans_lt hs) (w.e x)
    rw [← w.card,← r.fibre_size S x,card_image_of_injective _ w.e.injective] at e
    exact e
  intro d h₁ h₂
  rw [w.card,field_size r k s]
  simpa only [index,List.length_map] using three (w.index d)
    ((List.length_map ..).trans h₁) (by simpa only [index,List.length_map] using h₂)

theorem pass (k C i : ℕ) :
    (tests A k b C s).Pass C s z t i ↔ (tests B k b C s).Pass C s z' t' i :=
  ⟨a.symm.pull fit i, a.pull fit i⟩

theorem checks (k C : ℕ) :
    Checks A k b C s z t (neutral A b C) ↔ Checks B k b C s z' t' (neutral B b C) := by
  rw [Checks,Checks,Fintype.card_congr w.e]
  exact forall_congr' fun i => forall_congr' fun _ => a.pass fit k C i

end QIso.Geometry.Marked.Aligned

