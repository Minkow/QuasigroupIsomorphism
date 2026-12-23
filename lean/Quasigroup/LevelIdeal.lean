import Quasigroup.LeadingTerm
import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-! Every intermediate set is a two-sided ideal. The test descends
at each step precisely by taking the kernel of the next coefficient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial
universe u v w
variable {R : Type u} [Ring R] {F : Type v} [CommRing F] {ν : Type w}
    [Fintype ν] [DecidableEq ν] (ρ : R →+* Matrix ν ν F)

theorem vanish (d : ℕ) : level ρ d 0 := by
  intro z
  simp [Matrix.charpolyRev]

theorem neg {d : ℕ} {a : R} (ha : level ρ d a) : level ρ d (-a) := by
  simpa only [mul_neg,mul_one] using right ρ ha (-1)

def stage (d : ℕ) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | level ρ (d+1) x} (vanish ρ _)
    (fun ha hb => plus ρ ha (Nat.succ_pos d) hb)
    (fun ha => neg ρ ha) (fun ha => left ρ ha _) (fun ha => right ρ ha _)

theorem mem_stage (d : ℕ) (x : R) : x ∈ stage ρ d ↔ level ρ (d+1) x :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

def test (d : ℕ) (x y : R) : F := (ρ (x*y)).charpolyRev.coeff d

theorem step (d : ℕ) (pos : 0 < d) (x : R) :
    level ρ (d+1) x ↔ level ρ d x ∧ ∀ y, test ρ d x y = 0 := by
  constructor
  · intro h
    refine ⟨fun y => (pow_dvd_pow _ (Nat.le_succ d)).trans (h y),fun y => ?_⟩
    have h' := X_pow_dvd_iff.mp (h y) d (Nat.lt_succ_self _)
    rwa [coeff_sub,coeff_one,if_neg pos.ne',sub_zero] at h'
  rintro ⟨old,h⟩ y
  apply X_pow_dvd_iff.mpr
  intro k hk
  by_cases e : k = d
  · subst k
    rw [coeff_sub,coeff_one,if_neg pos.ne',sub_zero]
    exact h y
  exact X_pow_dvd_iff.mp (old y) k (by omega)

variable {d : ℕ} {x : R} (pos : 0 < d) (hx : level ρ d x)
include pos hx

theorem row (y z : R) : test ρ d x (y+z) = test ρ d x y + test ρ d x z := by
  unfold test
  rw [mul_add,lead ρ (right ρ hx y) pos]

theorem column (y z : R) : test ρ d (x+z) y = test ρ d x y + test ρ d z y := by
  unfold test
  rw [add_mul,lead ρ (right ρ hx y) pos]

end QIso.DirectRadical
