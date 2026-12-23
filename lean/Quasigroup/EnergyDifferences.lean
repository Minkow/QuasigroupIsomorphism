import Quasigroup.EnergyWalks

/-! An explicit small-difference estimate. Summing over the alternating-sum fibers avoids any invariant choice of endpoints. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A]
  (S T : Finset A) (τ : ℝ)

variable (c : ℝ) (y : A)

theorem packing (p : 0 ≤ τ) :
    let C := core S T τ c y
    num (C-C) * ((num C - 2*c)*τ^2) ≤ num T^4 := by
  let C := core S T τ c y
  have h : num (C-C) * ((num C-2*c)*τ^2) ≤ ∑ a ∈ C-C, freq (codes T) code a := by
    apply many
    intro a e
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp e
    exact (mul_le_mul_of_nonneg_right (middle S T τ c hu hv) (sq_nonneg _)).trans
      ((lower S T τ y u v p).trans (upper S T τ y u v))
  apply h.trans
  rw [freq_sum]
  exact (num_mono (filter_subset _ _)).trans_eq
    (by rw [codes,num_product,num_product]; ring)

theorem constants {M L X Z r : ℝ} (m : 0 < M) (l : 0 ≤ L) (n : 0 ≤ Z) (p : 0 < r)
    (h : L*r ≤ M) (a : 3*r*M/4 ≤ X)
    (w : Z*((X-2*(r*M/8))*(r^2*M/32)^2) ≤ L^4) :
    Z*r^10 ≤ 4096*X := by
  have e := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show r*M/2 ≤ X-2*(r*M/8) by linarith)
      (sq_nonneg (r^2*M/32))) n).trans w
  have d := (mul_le_mul_of_nonneg_right e (pow_nonneg p.le 4)).trans
    ((mul_pow L r 4).symm.trans_le (pow_le_pow_left₀ (mul_nonneg l p.le) h 4))
  have t : Z*r^9 ≤ 2048*M := by
    apply le_of_mul_le_mul_right _ (pow_pos m 3)
    linarith only [d]
  have b := mul_le_mul_of_nonneg_right t p.le
  nlinarith only [b,a,mul_pos p m]

end QIso.Energy

