import Quasigroup.ThinningLists

/-! Work with negative log density only for the analysis. The actual tests compare integers. The sparse and dense sides of the unary gap are both strict. -/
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
variable {W l d m : ℕ} {η : ℝ}

def loss := -Real.logb 2 (mass A)

def start (W l : ℕ) : ℝ := ↑(Palette.coeff W*(l+1))

omit [DecidableEq X]
theorem mass_eq (v : A.Nonempty) : mass A = (2:ℝ)^(-loss A) := by
  rw [loss,neg_neg,Real.rpow_logb (by norm_num) (by norm_num) (mass_pos _ v)]

theorem deficit (v : A.Nonempty) :
    mass A * (2:ℝ)^(loss A) = 1 := by
  rw [mass_eq A v,← Real.rpow_add (by norm_num),neg_add_cancel,Real.rpow_zero]

omit [AddCommGroup X] in
theorem valid (v : Palette.Bad (Palette.cutoff W l) A) : A.Nonempty :=
  card_pos.mp ((Nat.zero_le _).trans_lt v.1)

theorem initial (v : Palette.Bad (Palette.cutoff W l) A) :
    start W l < loss A := by
  have e : mass A * (Palette.cutoff W l : ℝ) < 1 := by
    rw [mass,div_mul_eq_mul_div,div_lt_one (Nat.cast_pos.mpr Fintype.card_pos)]
    unfold num
    exact_mod_cast v.2
  have h := valid A v
  have u : (Palette.cutoff W l : ℝ) < (2:ℝ)^(loss A) :=
    lt_of_mul_lt_mul_left (e.trans_eq (deficit A h).symm) (mass_nn A)
  apply (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
  rw [start,Real.rpow_natCast]
  simpa only [Palette.cutoff,Nat.cast_pow,Nat.cast_ofNat] using u

omit [AddCommGroup X] in
theorem substantial (v : Palette.Bad (Palette.cutoff W l) A) (w : 0 < W) (y : p ≤ 2^W) :
    p^(W*l) ≤ A.card := by
  have r : W^2 ≤ W^3 := Nat.pow_le_pow_right w (by decide)
  apply le_trans _ v.1.le
  apply (Nat.pow_le_pow_left y _).trans
  rw [← pow_mul,Palette.cutoff,Palette.coeff,show W*(W*l)=W^2*l by ring]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (Nat.le_succ _))

theorem cost (v : A.Nonempty) (u : loss A ≤ η*d) :
    (Fintype.card X:ℝ) ≤ num A*2^(η*d) := by
  have y := deficit A v
  rw [mass,div_mul_eq_mul_div,div_eq_iff (by positivity : (Fintype.card X:ℝ) ≠ 0),one_mul] at y
  exact y.symm.le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) u) (num_zero _))

end QIso.Thinning

