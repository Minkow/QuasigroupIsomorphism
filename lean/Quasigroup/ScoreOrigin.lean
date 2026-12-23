import Quasigroup.ScoreDirections

/-! Enumerate the scalar tables attached to each allowed symmetric form by scanning just one full set of linear shifts. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate
open scoped Classical
open Predictor
variable {G : Type u} [AddCommGroup G] [Fintype G] [Module (ZMod n) G]
  (g : G → ℤ) (q : G → ZMod n)
variable {b : ℕ} {C : Type v} [Fintype C] (F : C → G → ℤ)
variable {M : AddSubgroup (Form G)}

structure Origin (n : ℕ) [NeZero n] (M : AddSubgroup (Form G)) where
  seed : M → G → ZMod n
  sound : ∀ B : M, B.val = transpose B.val → Fits (seed B, B.val)

theorem base_exists (good : Regular n M) : Nonempty (Origin n M) := by
  have h (B : M) : ∃ f : G → ZMod n, B.val = transpose B.val → Fits (f,B.val) := by
    by_cases e : B.val = transpose B.val
    · obtain ⟨t,s⟩ := (integrable _).mpr e
      obtain ⟨q,r⟩ := represent M good t (s.symm ▸ B.property)
      exact ⟨q,fun _ => by rw [← s]; exact fits_of r⟩
    exact ⟨0,fun u => (e u).elim⟩
  exact ⟨⟨fun B => (h B).choose,fun B => (h B).choose_spec⟩⟩

variable (O : Origin n M) (B : M)

def probe (χ : Dual G) : Pair n G := (table (O.seed B) χ,B.val)

theorem probe_ok (s : B.val = transpose B.val) (χ : Dual G) :
    probe O B χ ∈ valid n M := by
  have k := O.sound B s
  refine ⟨B.property,?_⟩
  have e (x) : primitive n (table (O.seed B) χ x) = (k.phase.shift χ).q x := by
    rw [table,AddChar.map_add_eq_mul,eval_row]
    rfl
  exact fits_of e

theorem all_probes (q : G → ZMod n) (h : Fits (q,B.val)) :
    ∃ χ, table (O.seed B) χ = q := by
  have s := h.phase.symmetric
  obtain ⟨χ,r⟩ := shift_table (O.sound B s) h.phase rfl
  exact ⟨χ,funext fun x => primitive_inj (r x)⟩

end QIso.Fourier.Score

