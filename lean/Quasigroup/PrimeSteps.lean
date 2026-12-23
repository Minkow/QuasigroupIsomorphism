import Quasigroup.LiftParameter
import Mathlib.FieldTheory.Finite.Basic

/-! At a nonzero next coefficient the exponent is necessarily a
power of the characteristic. This is a polynomial identity, not an
identity of functions on the finite field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial
universe u v w
variable {R : Type u} [Ring R] {F : Type v} [Field F] {ν : Type w}
    [Fintype ν] [DecidableEq ν] (ρ : R →+* Matrix ν ν F)

variable (p : ℕ) [Fact p.Prime] [CharP F p]

theorem exponent {d : ℕ} (pos : 0 < d)
    (eq : (1+(X:F[X]))^d = 1+X^d) : ∃ i : ℕ, d = p^i := by
  obtain ⟨i,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p
    (Fact.out : p.Prime).ne_one
  refine ⟨i,?_⟩
  have t : (1+(X:F[X]))^m = 1+X^m := by
    apply iterateFrobenius_inj _ p i
    rw [iterateFrobenius_def,iterateFrobenius_def,add_pow_char_pow 1 (X^m),
      one_pow,← pow_mul,← pow_mul,Nat.mul_comm m,eq]
  by_cases one : m = 1
  · rw [one,mul_one]
  have c := congrArg (fun z : F[X] => z.coeff 1) t
  simp only [coeff_one_add_X_pow,Nat.choose_one_right,coeff_add,coeff_one,coeff_X_pow,
    if_neg (Ne.symm one),if_neg (Nat.one_ne_zero),add_zero] at c
  exact (hm ((CharP.cast_eq_zero_iff F p m).mp c)).elim

theorem nonzero {a : R} {d : ℕ} (pos : 0 < d) (h : level ρ d a)
    (b : R) (ne : test ρ d a b ≠ 0) : ∃ i : ℕ, d = p^i :=
  exponent p pos (mul_left_cancel₀ (C_ne_zero.mpr ne) (polynomial_identity ρ pos h b))

theorem skip {a : R} {i : ℕ} (n : ℕ) (lo : p^i < n) (hi : n ≤ p^(i+1))
    (h : level ρ (p^i+1) a) : level ρ n a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = p^i
    · rwa [e]
    have old := ih (by omega) (by omega)
    refine (step ρ n (by omega) a).mpr ⟨old,fun b => ?_⟩
    by_contra ne
    obtain ⟨k,rfl⟩ := nonzero ρ p (by omega) old b ne
    have pos := (Fact.out : p.Prime).pos
    by_cases l : k ≤ i
    · have t := Nat.pow_le_pow_right pos l
      omega
    have t := Nat.pow_le_pow_right pos (show i+1 ≤ k by omega)
    omega

theorem batch (i : ℕ) (x : R) :
    level ρ (p^(i+1)) x ↔ level ρ (p^i) x ∧ ∀ y, test ρ (p^i) x y = 0 := by
  have lt := pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (Nat.lt_succ_self i)
  rw [← step ρ _ (pow_pos (Fact.out : p.Prime).pos _)]
  exact ⟨fun h y => (pow_dvd_pow _ lt).trans (h y),skip ρ p _ lt le_rfl⟩

end QIso.DirectRadical
