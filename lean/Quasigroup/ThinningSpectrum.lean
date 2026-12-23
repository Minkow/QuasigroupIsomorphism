import Quasigroup.ThinningDensity

/-! Use the actual density squared as a threshold for individual coefficients. Its numerator and denominator are already integers. This removes a parameter-dependent real comparison from the spectral test. -/
noncomputable section
open scoped Classical ComplexConjugate
set_option autoImplicit false
namespace QIso.Thinning
open Finset Fourier Fourier.Score Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p : ℕ}
open Shifts Fourier.Predictor

theorem pair_mass (h : X) :
    mass (cut A h) = mean (fun x => (mark A (x+h):ℝ)*mark A x) := by
  rw [← mark_mass]
  apply mean_congr
  intro x
  by_cases u : x ∈ A <;> by_cases v : x+h ∈ A <;> simp [mark,cut,u,v]

theorem moment1 : mean (fun h => mass (cut A h)) = mass A ^ 2 := by
  simp_rw [pair_mass]
  rw [mean_comm (fun h x => (mark A (x+h):ℝ)*mark A x),sq,← mark_mass,← mean_left]
  apply mean_congr
  intro x
  rw [mean_right]
  exact congrArg (fun z : ℝ => z*(mark A x:ℝ))
    (mean_comp (Equiv.addLeft x) (fun y => (mark A y:ℝ)))

theorem ceiling (χ : Dual X) : ‖hat (complex (mark A)) χ‖ ≤ mass A := by
  apply (norm_mean_le _).trans_eq
  rw [← mark_mass]
  apply mean_congr
  intro x
  by_cases a : x ∈ A <;> simp [complex,mark,a,χ.norm_apply]

variable [Fact p.Prime] [Module (ZMod p) X]

def band (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] :=
  hits (mark A) (fun _ => (0 : ZMod p)) (A.card^2) (Fintype.card X^2)

theorem price : num (band A p)*mass A^4 ≤ (p:ℝ) := by
  have v := Score.limit (mark A) (fun _ => (0 : ZMod p))
    (a := A.card^2) (b := Fintype.card X^2) (Nat.pow_pos Fintype.card_pos) (binary A)
  rw [Nat.cast_pow,Nat.cast_pow,← div_pow,← pow_mul] at v
  exact v

theorem outside {χ : Dual X} (e : χ ∉ band A p) :
    ‖hat (complex (mark A)) χ‖ < mass A^2 := by
  apply lt_of_not_ge
  intro v
  apply e
  apply retained _ _ (Nat.pow_pos Fintype.card_pos)
  simpa only [correlation,Score.table,zero_add,eval_row,hat,mass,num,div_pow,Nat.cast_pow]
    using v

end QIso.Thinning

