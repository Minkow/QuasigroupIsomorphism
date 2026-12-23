import Quasigroup.FlagRunTables

/-! Compute the common exponent as the product of the distinct input primes. No repeated occurrence, dual type, or refinement increases the modulus. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}
variable [Fintype I]
open Wiring.Copies Finset

variable (A : I → Axis.{u})

def fields := univ.image (fun i => (A i).p)
def modulus := ∏ p ∈ fields A, p

theorem primes {p : ℕ} (h : p ∈ fields A) : p.Prime := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (A i).prime

theorem squarefree : Squarefree (modulus A) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj ne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (primes A hi) (primes A hj)).mpr ne)
  exact fun i hi => (primes A hi).squarefree

theorem divisor (i : I) : (A i).p ∣ modulus A :=
  Finset.dvd_prod_of_mem (fun p => p) (mem_image_of_mem _ (mem_univ i))

theorem modulus_bound (cost : Real.logb 2 (modulus A) ≤ (d:ℝ)^σ) :
    modulus A ≤ 2^size d := by
  have h := cost.trans (Nat.le_ceil _)
  have p := (squarefree A).ne_zero.bot_lt
  rw [Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr p),Real.rpow_natCast] at h
  exact_mod_cast h

end QIso.FlagRun

