import Quasigroup.InterpolateAbsorb

/-! Affine enumeration in the paper's parameter range. This theorem counts records and bounds every fixed power of the controlling expression. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
open Filter
namespace Paper

theorem product {d W : ℝ} (h : 1 ≤ d) (w : W ≤ d^(0.000001:ℝ)) :
    (2:ℝ)^(W*d) ≤ 2^(d^(1.000001:ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (mul_le_mul_of_nonneg_right w (show 0 ≤ d by linarith)).trans_eq
  rw [show (1.000001:ℝ) = 0.000001+1 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]

theorem threshold (d : ℝ) (m a : ℕ) :
    m ≤ reciprocal d*a ↔ (reciprocal d : ℝ)⁻¹ * m ≤ a := by
  have p : 0 < (reciprocal d : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  rw [inv_mul_le_iff₀ p]
  exact_mod_cast Iff.rfl

theorem listing (k : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ (W : ℝ), W ≤ d^(0.000001:ℝ) →
    ∀ (X : Type u) [AddCommGroup X] [DecidableEq X] [Fintype X]
      (Y : Type v) [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
      (xs : List X) (R : X → Finset Y), (∀ x, x ∈ xs) →
      (Fintype.card X : ℝ) ≤ 2^(W*d) → (Fintype.card Y : ℝ) ≤ 2^(W*d) →
      (∀ x, (R x).card ≤ reciprocal d) →
      let b := reciprocal d
      (∀ f, f ∈ solve b xs R ↔ Aff f ∧
        (b:ℝ)⁻¹ * Fintype.card X ≤ ((winning R f).card:ℝ)) ∧
      (solve b xs R).card ≤ records b xs R ∧
      records b xs R + 1 ≤ controlling (Fintype.card X) (Fintype.card Y) b b ∧
      (controlling (Fintype.card X) (Fintype.card Y) b b : ℝ)^k ≤ 2^(d^(1.1:ℝ)) := by
  filter_upwards [sizes,slack k,eventually_ge_atTop 1] with d scaleOK powerOK hd
  intro W w X _ _ _ Y _ _ _ xs R full hX hY fiber
  have s := scaleOK _ _ (reciprocal d) (reciprocal d) Fintype.card_pos
    (hX.trans (product hd w)) (hY.trans (product hd w)) le_rfl le_rfl
  refine ⟨fun f => ?_,accounts _ _ _,log_estimate fiber _ _,powerOK _ s.envelope⟩
  rw [solve_iff full,threshold]

end Paper
end QIso.Interpolate

