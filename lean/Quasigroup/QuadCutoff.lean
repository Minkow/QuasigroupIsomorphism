import Quasigroup.QuadCriterion
import Quasigroup.Colour

/-! Every phase with large correlation is represented by the common value group. Orthogonality will be used only after the exact bounded relation test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Predictor
variable {Γ : Set (Pair n G)} {k : ℕ}
variable {M : AddSubgroup (Form G)}

def correlation (f : G → ℂ) (q : G → ZMod n) :=
  mean fun x => f x * conj (primitive n (q x))

def Retains (Γ : Set (Pair n G)) (M : AddSubgroup (Form G)) (f : G → ℂ) (ρ : ℝ) :=
  ∀ w ∈ valid n M, ρ < ‖correlation f w.1‖ → w ∈ Γ

variable (m : Γ ⊆ valid n M) (safe : Clean Γ (slots M)) {ρ : ℝ} {f : G → ℂ}

theorem cutoff (ok : Represented n M) (saved : Retains Γ M f ρ)
    (t : Phase G) (a : t.B ∈ M)
    (miss : ∀ i, ((generate m safe).tuple i).q ≠ t.q) :
    ‖mean (t.remove f)‖ ≤ ρ := by
  by_contra! h
  obtain ⟨q,e⟩ := ok t a
  have u : ρ < ‖correlation f q‖ := by
    simpa only [correlation,e,Phase.remove] using h
  have r : (q,t.B) ∈ Γ := saved _ ⟨a,fits_of e⟩ u
  obtain ⟨i,g⟩ := (generate m safe).contains _ (AddSubgroup.subset_closure r)
  exact miss i (g.trans (funext e))

def transposeClosed (M : AddSubgroup (Form G)) := ∀ B ∈ M, transpose B ∈ M

def IsLarge (M : AddSubgroup (Form G)) (r : ℝ) :=
  ∀ B ∈ M, B ≠ 0 → density (fun h => B h = 0) ≤ r^2

def Captured (M : AddSubgroup (Form G)) (bad : G → Prop) (f : G → ℂ) (ρ : ℝ) :=
  ∀ h, ¬ bad h → ∀ ξ, (∀ B ∈ M, B h ≠ ξ) → ‖hat (diff f h) ξ‖ ≤ ρ

omit [Fintype G] in
theorem listing : Set.range (fun B : M => B.val) = (M : Set (Form G)) := Subtype.range_coe

end Predictor

end QIso.Fourier

