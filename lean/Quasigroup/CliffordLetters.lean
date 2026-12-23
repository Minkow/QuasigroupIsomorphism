import Quasigroup.CliffordFamily

/-! Two extra letters in the deleted representation cost no additional asymptotic or finite-parameter allowance. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

omit [Fact p.Prime] in
theorem factorial_shift {a : ℕ} (h : 8 ≤ a) : (a+2).factorial ≤ a^a := by
  induction a, h using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    have cubic : (a+3)*a^2 ≤ (a+1)^3 := by
      calc
        _ ≤ (a+3)*a^2 + (3*a+1) := Nat.le_add_right ..
        _ = _ := by ring
    calc
      _ = (a+3)*(a+2).factorial := Nat.factorial_succ (a+2)
      _ ≤ (a+3)*a^a := Nat.mul_le_mul_left _ ih
      _ = ((a+3)*a^2)*a^(a-2) := by
        rw [mul_assoc,←pow_add,show 2+(a-2) = a by omega]
      _ ≤ (a+1)^3*(a+1)^(a-2) := Nat.mul_le_mul cubic
        (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = _ := by rw [←pow_add,show 3+(a-2) = a+1 by omega]

theorem factorial_budget {a : ℕ} (pos : 0 < a) (cap : a ≤ d) :
    (a+2).factorial ≤ p^(needed c d) := by
  let b := max (costLog d) (max 5 c)
  have hp := (Fact.out : p.Prime).two_le
  have bump {n : ℕ} (u : n ≤ b) : 2^n ≤ p^b :=
    (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) u)
  have f : (a+2).factorial ≤ (p^b)^a := by
    by_cases h : 8 ≤ a
    · have l : a ≤ p^b := cap.trans ((Nat.lt_log2_self (n := d)).le.trans
        (bump (show costLog d ≤ b from le_max_left ..)))
      exact (factorial_shift h).trans (Nat.pow_le_pow_left l _)
    have e : (a+2).factorial ≤ (2^5)^a := by
      have t : ∀ i ≤ 7, 0 < i → (i+2).factorial ≤ (2^5)^i := by decide
      exact t a (by omega) pos
    exact e.trans (Nat.pow_le_pow_left (bump
      (show 5 ≤ b from (le_max_left ..).trans (le_max_right ..))) _)
  rw [←pow_mul] at f
  exact f.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left b cap))

end QIso.Clifford

