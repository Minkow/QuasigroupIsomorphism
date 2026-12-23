import Quasigroup.ReturnBudget

/-! Even after discarding words, every computed sum set has at least the size of the alphabet. This verifies the lower endpoint of the energy tests in the induction. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) {W l d p s : ℕ}
variable {D E L b τ ε : ℝ}
variable {t : ℕ}
variable {A K} (h : Budget A K D b L τ t) (r : Regular A K D b t)

def Controlled (A : Finset X) (K t s : ℕ) (D L : ℝ) :=
  omitted A K s ≤ ((s:ℝ)*D^t*L)*num A^s

theorem rough (A : Finset X) (K i : ℕ) : num (sumsAt A K i) ≤ num A^i := by
  unfold num
  exact_mod_cast card_bound A K i

include h in
theorem enough (q : s ≤ t) (y : Controlled A K t s D L) :
    num A^s ≤ 2*∑ x, good A K s x := by
  unfold Controlled omitted at y
  linarith [mul_le_mul_of_nonneg_right (h.half q) (pow_nonneg (num_zero A) s)]

include h r in
theorem mass (p : 1 ≤ s) (q : s ≤ t) (y : Controlled A K t s D L) :
    num A^s ≤ 2*D^t*num (sumsAt A K s) := by
  have u := total_bound A K (bounded A K h.limit h.base r p q)
  linarith [enough h q y]

include h r in
theorem full_size (p : 1 ≤ s) (q : s ≤ t) (y : Controlled A K t s D L) :
    num A ≤ num (sumsAt A K s) := by
  rcases p.eq_or_lt with e|e
  · rw [← e,one A K h.limit]
  apply le_of_mul_le_mul_left _ (show 0 < 2*D^t by linarith [h.big])
  exact (mul_le_mul_of_nonneg_right h.large (num_zero _)).trans
    ((show num A * num A ≤ num A^s by
      rw [← sq]; exact pow_le_pow_right₀ h.mass e).trans (mass h r p q y))

def Low (A : Finset X) (K t : ℕ) (τ : ℝ) :=
  ∀ s, 1 ≤ s → s < t → num A ≤ num (sumsAt A K s) →
    power (sumsAt A K s) ≤ τ*num (sumsAt A K s)^3

include h r in
theorem infrequent (low : Low A K t τ) (p : 1 ≤ s) (q : s < t)
    (y : Controlled A K t s D L) :
    hits A (sumsAt A K s) (hot A (sumsAt A K s) K) <
      L*num (sumsAt A K s)*num A := by
  have g := full_size h r p q.le y
  have pos := num_pos.mp ((num_pos.mpr h.live).trans_le g)
  have z := r s p q
  by_contra! a
  have cut := retained _ _ _ h.discard a
  exact a.not_gt (exclude A (good A K s) h.live pos (rough _ _ s)
    h.freq h.thick.le (zero_le_one.trans h.big) h.tau (h.payment q.le) (h.allowance q.le)
    (low s p q g) (bounded A K h.limit h.base r p q.le) (good_nn _ _ s)
    (good_le _ _ s) y (filter_subset _ _) cut z.columns_bound z.rows_bound)

end QIso.Returns

