import Quasigroup.ScoreExact

/-! Exact comparison with a rational threshold. A single large coefficient is sufficient for acceptance, including equality at the threshold. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate
variable {X : Type u} [Fintype X] (g : X → ℤ) (q : X → ZMod n)
open Predictor

def complex (x : X) : ℂ := g x

theorem catches : ‖correlation (complex g) q‖^2 ≤ score g q := by
  have h : correlation (complex g) q = mean (wave g q 1) := by
    apply mean_congr
    intro x
    simp only [wave,one_mul,complex]
  rw [h]
  exact single_le_sum (f := fun u => ‖mean (wave g q u)‖^2)
    (fun _ _ => sq_nonneg _) one

theorem nn : 0 ≤ raw g q := by
  have p := (sq_nonneg _).trans (catches g q)
  rw [exact_score] at p
  cases isEmpty_or_nonempty X with
  | inl h => simp [raw]
  | inr h =>
    have k : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have r := (le_div_iff₀ (by positivity : 0 < (Fintype.card X:ℝ)^2)).mp p
    rw [zero_mul] at r
    exact_mod_cast r

variable [Nonempty X] {a b : ℕ}

theorem passes_iff (d : 0 < b) :
    passes g q a b = true ↔ ((a:ℝ)/b)^2 ≤ score g q := by
  have k : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [passes,decide_eq_true_eq,exact_score,div_pow,
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm (raw g q:ℝ),← mul_pow]
  norm_cast

theorem passes_of (d : 0 < b) (c : (a:ℝ)/b ≤ ‖correlation (complex g) q‖) :
    passes g q a b = true :=
  (passes_iff g q d).mpr ((pow_le_pow_left₀ (by positivity) c 2).trans (catches g q))

end QIso.Fourier.Score

