import Quasigroup.LeftFactor

/-! A determinant congruence without decomposing the algebra. In
degree at least two, every correction term vanishes after truncation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial
universe u v w
variable {R : Type u} [Ring R] {F : Type v} [CommRing F] {ν : Type w}
    [Fintype ν] [DecidableEq ν] (ρ : R →+* Matrix ν ν F)

def level (d : ℕ) (x : R) : Prop :=
  ∀ z : R, (X:F[X])^d ∣ (ρ (x*z)).charpolyRev - 1

variable {d : ℕ} {a : R} (pos : 0 < d) (ha : level ρ d a)
include pos ha

theorem dilute {n : ℕ} (hn : 2 ≤ n) (z : R) :
    cut F (d+1) (det ρ (factor n (a*z))) = 1 := by
  rw [← map_one (cut F (d+1)),equal_iff,dilated,← map_one (expand F n),← map_sub]
  obtain ⟨s,hs⟩ := ha z
  rw [hs,map_mul,map_pow,expand_X,← pow_mul]
  have h := Nat.mul_le_mul_right d hn
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem erase (f : R[X]) (unit : constantCoeff f = 1)
    (n j : ℕ) (hn : 2 ≤ n) (eq : n+j = d+1) (t : R[X]) :
    cut F (d+1) (det ρ (f + X^n*C a*t)) = cut F (d+1) (det ρ f) := by
  induction j generalizing n t with
  | zero =>
    rw [Nat.add_zero] at eq
    rw [eq,mul_assoc]
    exact negligible ρ (d+1) _ _
  | succ j ih =>
    obtain ⟨l,he⟩ := peel a f unit (show 0 < n by omega) t
    have h := congrArg (fun w => cut F (d+1) (det ρ w)) he
    simp only [product,map_mul,dilute ρ pos ha hn,one_mul] at h
    exact h.trans (ih (n+1) (by omega) (by omega) l)

theorem multiplicative (b : R) :
    cut F (d+1) (ρ (a+b)).charpolyRev =
    cut F (d+1) ((ρ a).charpolyRev * (ρ b).charpolyRev) := by
  rw [← linear ρ (a+b),← linear ρ a,← linear ρ b,← product,initial]
  symm
  exact erase ρ pos ha _ (by simp [factor]) 2 (d-1) le_rfl (by omega) (C b)

end QIso.DirectRadical
