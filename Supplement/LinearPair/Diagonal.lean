import Supplement.LinearPair.Monomial

/-!
# Combining a diagonal and an elementary matrix in one generator

Over a field of order q the q-th power kills the elementary factor
and fixes the diagonal factor when their supports are disjoint.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearPair
open Matrix Subgroup BlockTest Steinberg
open BlockTest.Standard
attribute [local instance] naturalAction
universe u
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k l : N} {s t : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
  {g : SpecialLinearGroup N K} {H : Subgroup (SpecialLinearGroup N K)}

theorem zero (K : Type u) [Field K] (ij : i ≠ j) : move K ij 0 = 1 := by
  apply Subtype.ext
  simp [move,transvection]

theorem power (K : Type u) [Field K] (ij : i ≠ j) (n : ℕ) :
    (move K ij 1)^n = move K ij (n : K) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero]
  | succ n ih => rw [pow_succ,ih,add_move,Nat.cast_succ]

variable (h : 5 ≤ Fintype.card N)
include h

theorem torus_mul (ij : i ≠ j) (a b : Kˣ) : (std K h).torus ij (a*b) =
    (std K h).torus ij a * (std K h).torus ij b := by
  apply Special.columns
  intro r
  change (std K h).π ((std K h).torus ij (a*b)) • Special.axis K r =
    (std K h).π ((std K h).torus ij a * (std K h).torus ij b) • Special.axis K r
  funext x
  rw [map_mul,MulAction.mul_smul]
  have u (c : Kˣ) (v : N → K) : ((std K h).π ((std K h).torus ij c) • v) x =
      (scalars i j c x : K) * v x := (std K h).torus_weight ij c v x
  rw [u,u,u]
  by_cases p : x = i
  · simp [scalars,p,mul_assoc]
  by_cases q : x = j
  · subst x; simp [scalars,ij.symm,mul_assoc,mul_comm]
  simp [scalars,p,q]

theorem torus_pow (ij : i ≠ j) (a : Kˣ) (n : ℕ) : (std K h).torus ij (a^n) =
    ((std K h).torus ij a)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Cover.identity]
  | succ n ih => rw [pow_succ,pow_succ,torus_mul h,ih]

theorem disjoint (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (a : Kˣ) :
    Commute ((std K h).torus kl a) (move K ij 1) := by
  have t := conjugate h ((std K h).torus_weight kl a) ij 1
  simp only [MulAut.conj_apply,Equiv.refl_apply,scalars,if_neg ik,if_neg il,if_neg jk,if_neg jl,
    Units.val_one,one_mul,div_one] at t
  exact mul_inv_eq_iff_eq_mul.mp t

theorem separate [Fintype K] (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (a : Kˣ)
    (m : (std K h).torus kl a * move K ij 1 ∈ H) :
    (std K h).torus kl a ∈ H ∧ move K ij 1 ∈ H := by
  have d := H.pow_mem m (Fintype.card K)
  have e : a ^ Fintype.card K = a := Units.ext (by rw [Units.val_pow_eq_pow_val,FiniteField.pow_card])
  rw [(disjoint h ij kl ik il jk jl a).mul_pow,←torus_pow h,e,power,FiniteField.cast_card_eq_zero,
    zero,mul_one] at d
  exact ⟨d,(H.mul_mem_cancel_left d).mp m⟩

end QIso.Supplement.LinearPair
