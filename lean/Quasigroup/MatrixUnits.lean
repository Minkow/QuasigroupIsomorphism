import Quasigroup.MatrixDescent

/-! Construct a splitting from the regular action. A matrix model
is assumed to exist, but the construction never reads one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixModule
open Module
universe u v w
variable {K : Type u} [Field K] [Finite K] {A : Type v} [Ring A] [Nontrivial A] [Finite A] [Algebra K A]
    {W : Type u} [AddCommGroup W] [Module K W] (ρ : A →ₐ[K] End K W)
variable [Finite W] [Nontrivial W] {m : ℕ} [NeZero m]
    (model : Nonempty (Matrix (Fin m) (Fin m) K ≃ₐ[K] A))

abbrev Output (K A : Type*) [Field K] [Ring A] [Algebra K A] (m : ℕ) :=
  A ≃ₐ[K] Matrix (Fin m) (Fin m) K

def read (fit : finrank K W = m) : Output K A m :=
  letI : FiniteDimensional K W := Module.Finite.of_finite
  (AlgEquiv.ofBijective ρ (bijective ρ model fit)).trans
    (LinearMap.toMatrixAlgEquiv (finBasisOfFinrankEq K W fit))

def descend (n : ℕ) (bound : finrank K W < m * 2^(n+1)) : Output K A m := by
  induction n generalizing W with
  | zero =>
    by_cases h : finrank K W = m
    · exact read ρ model h
    have pair : Nontrivial ↥(shorter ρ (splitter ρ)) := proper ρ model h
    letI := pair
    have low := minimum (subaction ρ _ (stable ρ (splitter ρ))) model
    have cut := half ρ (splitter ρ)
    norm_num at bound
    omega
  | succ k ih =>
    by_cases h : finrank K W = m
    · exact read ρ model h
    letI := proper ρ model h
    apply ih (subaction ρ _ (stable ρ (splitter ρ)))
    have cut := half ρ (splitter ρ)
    rw [pow_succ,← Nat.mul_assoc] at bound
    omega

variable {R : Type u} [Ring R] [Algebra K R] [Finite R] [Nontrivial R]

def split (witness : Nonempty (Matrix (Fin m) (Fin m) K ≃ₐ[K] R)) : Output K R m :=
  descend (Algebra.lmul K R) witness m.log2 (by
    rw [square witness]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (NeZero.pos _))

def units (witness : Nonempty (Matrix (Fin m) (Fin m) K ≃ₐ[K] R))
    (i j : Fin m) : R := (split witness).symm (Matrix.single i j 1)

theorem product (witness : Nonempty (Matrix (Fin m) (Fin m) K ≃ₐ[K] R)) (i j l k : Fin m) :
    units witness i j * units witness l k = if j = l then units witness i k else 0 := by
  unfold units
  rw [← map_mul]
  split
  · rename_i eq
    subst l
    rw [Matrix.single_mul_single_same,one_mul]
  rename_i ne
  rw [Matrix.single_mul_single_of_ne _ _ _ _ ne,map_zero]

theorem identity (witness : Nonempty (Matrix (Fin m) (Fin m) K ≃ₐ[K] R)) :
    ∑ i, units witness i i = 1 := by
  have t := total (Algebra.lmul K R) (split witness).symm
  have h := LinearMap.congr_fun t 1
  rw [LinearMap.sum_apply] at h
  change ∑ i, units witness i i * 1 = 1 at h
  simpa only [mul_one] using h

end QIso.MatrixModule
