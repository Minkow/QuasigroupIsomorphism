import Quasigroup.ThinningGrowth

/-! Before crossing the prescribed density, the spectral list always fits. If too few independent points can be extracted then a detected translate increases the loss by a factor of at least three halves. -/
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
variable [Fact p.Prime] [Module (ZMod p) X]
  (L : List (X →+ ZMod p)) (full : ∀ y, y ∈ L)
  (w : 0 < W) (prime : p ≤ 2^W)

include full prime
theorem row_price (margin : 10*(W:ℝ) ≤ η*d) (v : A.Nonempty) (a : loss A ≤ η*d/10) :
    num (rows A L) ≤ 2^(η*d) := by
  rw [num,row_count A L full]
  apply le_of_mul_le_mul_right _ (pow_pos (mass_pos A v) 4)
  apply (price (p := p) A).trans
  rw [mass_eq A v,← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
  have j : (p:ℝ) ≤ (2:ℝ)^(W:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast prime
  exact j.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) W]))

include w in
theorem growing (v : 1 ≤ l) (a : A.Nonempty) (z : start W l < loss A)
    (small : (rows A L).card < p^(W*l)) {xs : List X} {h : X}
    (e : chooseShift A L xs = some h) :
    (cut A h).Nonempty ∧ start W (l+1) < loss (cut A h) ∧
      3/2 * loss A ≤ loss (cut A h) ∧ loss (cut A h) ≤ 2*loss A+1 := by
  have r : num (band A p)+1 ≤ (2:ℝ)^(W^2*l) := by
    have i := (Nat.pow_le_pow_left prime (W*l))
    rw [← pow_mul,show W*(W*l)=W^2*l by ring] at i
    rw [row_count A L full] at small
    unfold num
    exact_mod_cast (Nat.succ_le_of_lt small).trans i
  obtain ⟨b,c⟩ := selected A L full e
  obtain ⟨ne,j,k⟩ := increment (l := l) (W := W) A a b (c.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (by norm_num)) (sq_nonneg _)))
  have u := progresses w v z j
  exact ⟨ne,u.2,u.1,k⟩

end QIso.Thinning

