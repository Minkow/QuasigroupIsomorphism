import Supplement.LinearPair.Monomial

/-!
# Combining a diagonal and an elementary matrix in one generator

Over a field of order q the q-th power kills the elementary factor
and fixes the diagonal factor when the diagonal centralizes the elementary matrix.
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

end QIso.Supplement.LinearPair
