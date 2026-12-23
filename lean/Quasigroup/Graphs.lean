import Quasigroup.Swap
import Quasigroup.Mixed

/-! The graph union need not be disjoint. We pay for all graphs and
charge exceptional directions only once. -/
namespace QIso.Fourier
open Finset
open scoped Classical
noncomputable section
variable {G J : Type*} [AddCommGroup G] [Fintype G] [Fintype J]

theorem graph_slice {f : G → ℂ} (hf : Small f) (b : J → Dual G) {r : ℝ}
    (hoff : ∀ ξ, (∀ j, b j ≠ ξ) → ‖hat f ξ‖ ≤ r) :
    fourth f ≤ r^2 + ∑ j, ‖hat f (b j)‖ ^ 2 := by
  let pay (ξ : Dual G) (j : J) := if b j = ξ then ‖hat f (b j)‖ ^ 2 else 0
  have hp (ξ : Dual G) (j : J) : 0 ≤ pay ξ j := by unfold pay; split <;> positivity
  have hi (ξ : Dual G) :
      ‖hat f ξ‖ ^ 4 ≤ r^2 * ‖hat f ξ‖ ^ 2 + ∑ j, pay ξ j := by
    rw [show ‖hat f ξ‖ ^ 4 = ‖hat f ξ‖ ^ 2 * ‖hat f ξ‖ ^ 2 by ring]
    by_cases h : ∀ j, b j ≠ ξ
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hoff ξ h) 2) (sq_nonneg _))
        (sum_nonneg (fun j _ => hp ξ j))
    · push_neg at h
      obtain ⟨j, hj⟩ := h
      have hb := pow_le_pow_left₀ (norm_nonneg _) (hf.hat_bound ξ) 2
      rw [one_pow] at hb
      refine le_add_of_nonneg_of_le (by positivity) ?_
      refine (mul_le_of_le_one_left (sq_nonneg _) hb).trans ?_
      have hs := single_le_sum (fun k _ => hp ξ k) (mem_univ j)
      exact le_trans (le_of_eq (show ‖hat f ξ‖ ^ 2 = pay ξ j by simp [pay, hj])) hs
  refine (sum_le_sum (fun ξ _ => hi ξ)).trans ?_
  rw [sum_add_distrib, ← mul_sum, parseval, sum_comm]
  refine add_le_add (mul_le_of_le_one_right (sq_nonneg _) hf.energy_bound) ?_
  exact le_of_eq (sum_congr rfl fun j _ => by simp [pay])

def cube (f : G → ℂ) : ℝ := mean fun h => fourth (diff f h)

theorem graph_union {u : G → ℂ} (hu : Small u) (B : J → Form G) (bad : G → Prop)
    (r : ℝ) (hoff : ∀ h, ¬ bad h → ∀ ξ, (∀ j, B j h ≠ ξ) → ‖hat (diff u h) ξ‖ ≤ r) :
    cube u ≤ density bad + r^2 + ∑ j, beta u (B j) := by
  have hs (h : G) : fourth (diff u h) ≤
      (if bad h then (1:ℝ) else 0) + r^2 + ∑ j, ‖hat (diff u h) (B j h)‖ ^ 2 := by
    by_cases e : bad h
    · rw [if_pos e]
      have ht := fourth_bound (hu.diff_bound h) (hu.diff_bound h).hat_bound
      rw [one_pow] at ht
      exact (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ht (sq_nonneg _))
        (sum_nonneg (fun _ _ => sq_nonneg _)))
    · rw [if_neg e, zero_add]
      exact graph_slice (hu.diff_bound h) (fun j => B j h) (hoff h e)
  refine (mean_le hs).trans_eq ?_
  rw [mean_add, mean_add, mean_const, mean_sum]
  rfl

theorem graph_bound {u : G → ℂ} (hu : Small u) (B : Form G) {ρ : ℝ}
    (hs : B = transpose B → ∃ p : Phase G, p.B = B ∧
      ∀ ξ, ‖hat (p.remove u) ξ‖ ≤ 2*ρ)
    (ha : B ≠ transpose B → density (fun y => (B - transpose B) y = 0) ≤ (4 * ρ^2)^4) :
    beta u B ≤ 4 * ρ^2 := by
  by_cases h : B = transpose B
  · obtain ⟨p, rfl, hp⟩ := hs h
    exact p.symmetric_graph hu hp
  · have h4 := (skew_graph hu B).trans (ha h)
    by_contra! hb
    exact (not_lt_of_ge h4) (pow_lt_pow_left₀ hb (by positivity) (by decide))

end
end QIso.Fourier
