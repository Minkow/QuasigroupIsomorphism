import Quasigroup.ScoreBudget
import Quasigroup.QuadColours

/-! A common shortlist for every bit of a table. Test a reciprocal integer threshold and pay once for each surviving linear shift. -/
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

theorem bound (p : 0 < b) (s : Small (complex g)) :
    (hits g q 1 b).card ≤ n*b^2 := by
  have e := limit g q (a := 1) p s
  rw [Nat.cast_one,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity)] at e
  exact_mod_cast e

def batch (b : ℕ) := univ.biUnion fun c => hits (F c) q 1 b

theorem batch_limit (p : 0 < b) (u : ∀ c, Small (complex (F c))) :
    (batch q F b).card ≤ Fintype.card C * (n*b^2) := by
  rw [← card_univ]
  exact card_biUnion_le_card_mul _ _ _ fun c _ => bound (F c) q p (u c)

theorem one_bit (χ : Dual G) : χ ∈ batch q F b ↔ ∃ c, passes (F c) (table q χ) 1 b = true := by
  simp [batch,hits]

theorem sufficient (p : 0 < b) (c : C) (χ : Dual G)
    (v : 1/(b:ℝ) ≤ ‖correlation (complex (F c)) (table q χ)‖) :
    χ ∈ batch q F b := by
  rw [one_bit]
  exact ⟨c,passes_of _ _ p (by simpa only [Nat.cast_one] using v)⟩

end QIso.Fourier.Score

