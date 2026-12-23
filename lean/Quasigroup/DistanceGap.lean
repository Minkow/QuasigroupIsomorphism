import Quasigroup.DistanceScale

/-! Explicit integer rounding for the strict half-distance tests. Prime factors need not have bounded size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable {Z : Type w} {l r d T : ℕ} {P Q : X → Z}
open Forecast Filter

theorem ratio_lt (base : n ≤ 2^T) (slack : T*r+1 < finalBits d) :
    (n:ℝ)^r * (dyadic (finalBits d)+dyadic (finalBits d)) < 1 := by
  unfold dyadic
  rw [← two_mul,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul]
  have a : n^r * 2 < 2^finalBits d := by
    have y := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left base r)
    rw [← pow_mul,← pow_succ] at y
    exact y.trans_lt (Nat.pow_lt_pow_right (by decide) slack)
  exact_mod_cast a

theorem step_size (h : 1 ≤ T) (k : ℕ) : 2*(k+k) ≤ rows T k := by
  have u := Nat.mul_le_mul_right (4*k+1) h
  unfold rows
  omega

theorem gap (h : 1 ≤ T) (u : Enough T d) (base : n ≤ 2^T) :
    (n:ℝ)^(2*((budget d+1)+(budget d+1))) *
      (dyadic (finalBits d)+dyadic (finalBits d)) < 1 :=
  ratio_lt base ((Nat.add_le_add_right (Nat.mul_le_mul_left T (step_size h _)) 1).trans_lt u)

theorem frame_gap (u : Enough T d) (base : n ≤ 2^T) :
    2 * ((n:ℝ)^rows T (budget d+1) * dyadic (finalBits d)) < 1 := by
  rw [mul_left_comm,two_mul]
  exact ratio_lt base u

theorem primitive_gap (base : n ≤ 2^T) (k : ℕ) :
    n^(2*(k+k))*n < 2^rows T k := by
  rw [← pow_succ]
  have v := Nat.pow_le_pow_left base (2*(k+k)+1)
  rw [← pow_mul] at v
  exact v.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold rows; ring_nf; omega))

end QIso.Distance

