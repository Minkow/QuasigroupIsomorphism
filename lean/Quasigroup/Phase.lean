import Quasigroup.Bilinear

/-! Quadratic phases. Only the exact polarization identity is used,
including over groups of exponent two. -/
namespace QIso.Fourier
open scoped ComplexConjugate
noncomputable section

structure Phase (G : Type*) [AddCommGroup G] where
  q : G → ℂ
  B : Form G
  unit : ∀ x, ‖q x‖ = 1
  polar : ∀ h x, q (x+h) = q x * q h * B h x

variable {G : Type*} [AddCommGroup G] [Fintype G]

namespace Phase
omit [Fintype G] in
theorem symmetric (p : Phase G) : p.B = transpose p.B := by
  ext h x
  rw [transpose_apply]
  apply mul_left_cancel₀
    (show p.q x * p.q h ≠ 0 by
      have z (a : G) : p.q a ≠ 0 := norm_ne_zero_iff.mp (by rw [p.unit]; exact one_ne_zero)
      exact mul_ne_zero (z x) (z h))
  rw [← p.polar, mul_comm (p.q x), ← p.polar, add_comm]

def shift (p : Phase G) (χ : Dual G) : Phase G where
  q x := p.q x * χ x
  B := p.B
  unit x := by rw [norm_mul, p.unit, χ.norm_apply, one_mul]
  polar h x := by rw [p.polar, χ.map_add_eq_mul]; ring

def divide (p t : Phase G) : Phase G where
  q x := p.q x * conj (t.q x)
  B := p.B - t.B
  unit x := by rw [norm_mul, p.unit, Complex.norm_conj, t.unit, one_mul]
  polar h x := by
    rw [p.polar, t.polar, AddMonoidHom.sub_apply, AddChar.sub_apply, t.B h |>.map_neg_eq_inv]
    have hu := inv_eq_of_mul_eq_one_right (cancel_unit ((t.B h).norm_apply x))
    rw [hu, map_mul, map_mul]
    ring

omit [Fintype G] in
theorem difference (p : Phase G) (h x : G) : diff p.q h x = p.q h * p.B h x := by
  rw [diff, p.polar]
  linear_combination p.q h * p.B h x * cancel_unit (p.unit x)

def remove (p : Phase G) (u : G → ℂ) (x : G) := u x * conj (p.q x)

omit [Fintype G] in
theorem remove_small (p : Phase G) {u : G → ℂ} (hu : Small u) : Small (p.remove u) := by
  intro x
  rw [remove, norm_mul, Complex.norm_conj, p.unit, mul_one]
  exact hu x


theorem mean_corr (u : G → ℂ) : mean (corr u) = Complex.ofReal (‖mean u‖ ^ 2) := by
  rw [mean_square]
  unfold corr diff
  rw [mean_comm (fun h x => u (x+h) * conj (u x)),
    mean_comm (fun x y => u x * conj (u y))]
  exact mean_congr fun x => mean_equiv (Equiv.addLeft x) _ _ fun h => rfl

theorem polar_bound (p : Phase G) :
    ‖mean p.q‖ ^ 2 ≤ density (fun h => p.B h = 0) := by
  rw [← coe_norm (sq_nonneg _), ← mean_corr]
  refine (norm_mean_le _).trans (le_of_eq (mean_congr fun h => ?_))
  rw [corr, show diff p.q h = fun x => p.q h * p.B h x from funext (p.difference h)]
  simp only [ mean_left, norm_mul, p.unit, one_mul, norm_orth]

theorem corr_remove (p : Phase G) (u : G → ℂ) (h : G) :
    corr (p.remove u) h = conj (p.q h) * hat (diff u h) (p.B h) := by
  rw [corr, hat, ← mean_left]
  refine mean_congr fun x => ?_
  simp only [diff, remove, map_mul, starRingEnd_self_apply, p.polar]
  linear_combination
    conj (p.q h) * u (x+h) * conj (u x) * conj (p.B h x) * cancel_unit (p.unit x)

theorem on_graph (p : Phase G) (u : G → ℂ) :
    beta u p.B = fourth (p.remove u) := by
  rw [fourth_eq]
  refine mean_congr fun h => ?_
  rw [p.corr_remove, norm_mul, Complex.norm_conj, p.unit, one_mul]

theorem symmetric_graph (p : Phase G) {u : G → ℂ} (hu : Small u) {ρ : ℝ}
    (hc : ∀ χ, ‖hat (p.remove u) χ‖ ≤ 2 * ρ) : beta u p.B ≤ 4 * ρ ^ 2 := by
  rw [p.on_graph]
  exact (fourth_bound (p.remove_small hu) hc).trans_eq (by ring)

end Phase
end
end QIso.Fourier
