import Quasigroup.Erase
import Mathlib.Tactic.Ring

/-! The next coefficient is additive on the current space. Only
the first summand must pass the earlier tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial
universe u v w
variable {R : Type u} [Ring R] {F : Type v} [CommRing F] {ν : Type w}
    [Fintype ν] [DecidableEq ν] (ρ : R →+* Matrix ν ν F)

theorem first (M : Matrix ν ν F) : X ∣ M.charpolyRev - 1 := by
  rw [X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev,coeff_one_zero,sub_self]

theorem start (x : R) : level ρ 1 x := by
  intro z
  rw [pow_one]
  exact first _

theorem cycle (a b : R) : (ρ (a*b)).charpolyRev = (ρ (b*a)).charpolyRev := by
  rw [map_mul,map_mul,← Matrix.reverse_charpoly,← Matrix.reverse_charpoly,Matrix.charpoly_mul_comm]

variable {d : ℕ} {a : R} (ha : level ρ d a)
include ha

theorem right (b : R) : level ρ d (a*b) := fun z => by rw [mul_assoc]; exact ha (b*z)
theorem left (b : R) : level ρ d (b*a) := fun z => by
  rw [mul_assoc,cycle, mul_assoc]
  exact ha (z*b)

theorem identity : X^d ∣ (ρ a).charpolyRev - 1 := by simpa only [mul_one] using ha 1

variable (pos : 0 < d)
include pos

theorem additive (b : R) :
    X^(d+1) ∣ (ρ (a+b)).charpolyRev - ((ρ a).charpolyRev + (ρ b).charpolyRev - 1) := by
  have m := (equal_iff (d+1) _ _).mp (multiplicative ρ pos ha b)
  have q := mul_dvd_mul (identity ρ ha) (first (ρ b))
  rw [← pow_succ] at q
  convert dvd_add m q using 1
  ring

theorem lead (b : R) :
    (ρ (a+b)).charpolyRev.coeff d = (ρ a).charpolyRev.coeff d + (ρ b).charpolyRev.coeff d := by
  have h := X_pow_dvd_iff.mp (additive ρ ha pos b) d (Nat.lt_succ_self _)
  rw [coeff_sub,coeff_sub,coeff_add,coeff_one,if_neg pos.ne',sub_zero,sub_eq_zero] at h
  exact h

theorem plus {b : R} (hb : level ρ d b) : level ρ d (a+b) := by
  intro z
  rw [add_mul]
  have p := (pow_dvd_pow (X:F[X]) (Nat.le_succ d)).trans (additive ρ (right ρ ha z) pos (b*z))
  convert dvd_add p (dvd_add (ha z) (hb z)) using 1
  ring

end QIso.DirectRadical
