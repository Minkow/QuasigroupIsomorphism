import Quasigroup.ReturnUpper

/-! Clip the short rows before applying Cauchy-Schwarz. The actual number of hits cancels out of the initial return factor. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [Fintype X]
  (A : Finset X) (f g : X → ℝ)

variable (B T : Finset X)

def hits := ∑ w ∈ T, push A (ind B) w

omit [Fintype X] in
theorem hits_bound : hits A B T ≤ num B*num A := by
  classical
  rw [hits,exposure]
  exact few fun b _ => num_mono (filter_subset _ _)

omit [Fintype X] in
theorem enough_rows {L : ℝ} {C : Finset X} (z : A.Nonempty)
    (h : L*num B*num A ≤ hits A B T) (u : hits A B T ≤ 2*hits A C T) :
    L*num B ≤ 2*num C := by
  apply le_of_mul_le_mul_right _ (num_pos.mpr z)
  rw [mul_assoc 2]
  exact h.trans (u.trans (mul_le_mul_of_nonneg_left (hits_bound _ _ _) (by norm_num)))

theorem cancel {C : Finset X} {b : ℝ} (k : 0 ≤ b) (p : 0 < hits A B T)
    (q : hits A B T ≤ 2*hits A C T)
    (r : num T*(b*num A) ≤ hits A B T) (s : num C*(b*num A) ≤ hits A B T) :
    (b*num A/2)^2 * normSq (ind C) ≤ normSq (push A (ind C)) := by
  have u : T.Nonempty := by
    by_contra! v
    simp [not_nonempty_iff_eq_empty.mp v,hits] at p
  rw [norm_ind]
  apply le_of_mul_le_mul_left _ (num_pos.mpr u)
  have t := mul_le_mul r s (mul_nonneg (num_zero _) (mul_nonneg k (num_zero _))) p.le
  have y := pow_le_pow_left₀ p.le q 2
  have e : hits A C T ^ 2 ≤ num T * normSq (push A (ind C)) := support_mass _ _
  rw [← sq] at t
  apply le_trans _ e
  linarith

end QIso.Returns

