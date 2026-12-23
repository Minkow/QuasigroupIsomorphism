import Quasigroup.Parameter

/-! No interpolation over a small finite field is needed. Lift the
survivor condition to a polynomial parameter by induction on the
precision, using additivity one degree earlier. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial
universe u v w
variable {R : Type u} [Ring R] {F : Type v} [CommRing F] {ν : Type w}
    [Fintype ν] [DecidableEq ν] (ρ : R →+* Matrix ν ν F)

theorem mono (a b : R) (d k : ℕ) :
    test (evaluate ρ) d (C a) (C b * X^k) = C (test ρ d a b) * (X^k)^d := by
  rw [test,← mul_assoc,← map_mul,← X_pow_mul,map_mul,map_pow,variable_eq,← map_pow,constant_eq]
  exact homogeneous _ _ _ _

theorem extend {a : R} (i : ℕ) (h : level ρ (i+1) a) :
    level (evaluate ρ) (i+1) (C a) := by
  induction i with
  | zero => exact start _ _
  | succ i ih =>
    obtain ⟨prev,van⟩ := (step ρ _ (Nat.succ_pos _) a).mp h
    have old := ih prev
    refine (step _ _ (Nat.succ_pos _) _).mpr ⟨old,?_⟩
    intro z
    induction z using Polynomial.induction_on' with
    | add f g hf hg => rw [row _ (Nat.succ_pos _) old,hf,hg,add_zero]
    | monomial k b => rw [← C_mul_X_pow_eq_monomial,mono,van b,map_zero,zero_mul]

theorem times_one_plus (a b : R) (d : ℕ) :
    test (evaluate ρ) d (C a) (C b + C b * X) =
      C (test ρ d a b) * (1+X)^d := by
  rw [test,mul_add,← mul_assoc,← map_mul,← X_mul,map_add,map_mul (evaluate ρ) X,variable_eq,constant_eq,
    ← one_add_mul,← map_one (Matrix.scalar ν),← map_add]
  exact homogeneous _ _ _ _

theorem polynomial_identity {a : R} {d : ℕ} (pos : 0 < d) (h : level ρ d a)
    (b : R) :
    C (test ρ d a b) * (1+X)^d = C (test ρ d a b) * (1+X^d) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have old := extend ρ i h
  have l := mono ρ a b (i+1) 0
  have r := mono ρ a b (i+1) 1
  simp only [pow_zero,one_pow,mul_one,pow_one] at l r
  rw [← times_one_plus,row _ pos old,l,r,mul_add,mul_one]

end QIso.DirectRadical
