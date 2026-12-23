import Quasigroup.ThinningLoss

/-! A uniform factor of three halves replaces a summed error recurrence. At the same time the admissible threshold for the next number of names grows by at most three halves. -/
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

theorem start_one (w : 0 < W) : 1 ≤ start W l := by
  apply (Nat.one_le_cast (α := ℝ)).mpr
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos w)) (Nat.succ_pos _)

theorem first_step (w : 0 < W) : 2*((2:ℝ)+W^2*l) ≤ start W l := by
  have r : 1 ≤ W^3 := Nat.pow_pos w
  have t := Nat.mul_le_mul_right l (Nat.pow_le_pow_right w (by decide : 2 ≤ 3))
  have u : 2*(2+W^2*l) ≤ Palette.coeff W*(l+1) := by
    unfold Palette.coeff
    rw [Nat.mul_add _ l 1,mul_one,mul_assoc 1000]
    omega
  unfold start
  exact_mod_cast u

theorem next_step (v : 1 ≤ l) : start W (l+1) ≤ 3/2 * start W l := by
  unfold start
  push_cast
  have a : 1 ≤ (l:ℝ) := by exact_mod_cast v
  nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) (Palette.coeff W))]

omit [DecidableEq X] in
theorem increment {D : Finset X} (a : A.Nonempty)
    (z : mass A^2 ≤ 2*mass D) (t : mass D ≤ 4*(2:ℝ)^(W^2*l)*mass A^2) :
    D.Nonempty ∧ 2*loss A-(2+(W:ℝ)^2*l) ≤ loss D ∧ loss D ≤ 2*loss A+1 := by
  have pos : 0 < mass D := by linarith [pow_pos (mass_pos A a) 2]
  have b : D.Nonempty := by
    by_contra! e
    have y := not_nonempty_iff_eq_empty.mp e
    simp [y,mass,num] at pos
  have s : mass A^2 = (2:ℝ)^(-(2*loss A)) := by
    rw [mass_eq A a,← Real.rpow_mul_natCast (by norm_num)]
    push_cast
    congr 1
    ring
  rw [s,mass_eq D b,show (2:ℝ)*2^(-loss D) = (2:ℝ)^(1-loss D) by
    rw [sub_eq_add_neg,Real.rpow_add (by norm_num),Real.rpow_one],
    Real.rpow_le_rpow_left_iff (by norm_num)] at z
  rw [s,mass_eq D b,show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,← pow_add,
    ← Real.rpow_natCast,← Real.rpow_add (by norm_num),
    Real.rpow_le_rpow_left_iff (by norm_num)] at t
  push_cast at t
  exact ⟨b,by linarith,by linarith⟩

theorem progresses {x y : ℝ} (w : 0 < W) (v : 1 ≤ l) (h : start W l < x)
    (g : 2*x-(2+(W:ℝ)^2*l) ≤ y) :
    3/2*x ≤ y ∧ start W (l+1) < y := by
  have e : 3/2*x ≤ y := by linarith [first_step (l := l) w]
  exact ⟨e,by linarith [next_step (W := W) v]⟩

end QIso.Thinning

