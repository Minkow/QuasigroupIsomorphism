import Quasigroup.ReturnMultiplicity

/-! A single budget at the last length pays for every prior step. The frequency threshold, the clipping threshold and the multiplicity cap have separate roles. -/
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

structure Budget (D b L τ : ℝ) (t : ℕ) : Prop where
  limit : 1 < K
  base : 1 ≤ D
  thick : 0 < b
  clipped : b ≤ 1
  freq : 0 < L
  tau : 0 ≤ τ
  large : 2 * D^t ≤ num A
  discard : 2*(K:ℝ) ≤ L*num A
  price : 4*(D^t)^2 * τ < decay b t * L
  loss : 4*((t:ℝ)*D^t*L) ≤ decay b t

variable {A K}

theorem decay_le (h : 0 ≤ b) (y : b ≤ 1) (a : s ≤ t) :
    decay b t ≤ decay b s := by
  exact pow_le_pow_of_le_one (by positivity : 0 ≤ b/2)
    (by linarith) (Nat.mul_le_mul_left 2 a)

theorem decay_one (h : 0 ≤ b) (y : b ≤ 1) : decay b t ≤ 1 :=
  (decay_le h y (Nat.zero_le _)).trans_eq (by simp [decay])

namespace Budget
variable (h : Budget A K D b L τ t)
include h
omit [AddCommGroup X] [DecidableEq X] [Fintype X]

theorem big : 1 ≤ D^t := one_le_pow₀ h.base

theorem live : A.Nonempty :=
  num_pos.mp (by linarith [h.big,h.large])

theorem mass : 1 ≤ num A := by linarith [h.big,h.large]

theorem allowance (v : s ≤ t) : 4*((s:ℝ)*D^t*L) ≤ decay b s := by
  have y := h.big
  have u := h.freq
  exact (show 4*((s:ℝ)*D^t*L) ≤ 4*((t:ℝ)*D^t*L) by gcongr).trans
    (h.loss.trans (decay_le h.thick.le h.clipped v))

theorem half (v : s ≤ t) : (s:ℝ)*D^t*L ≤ 1/2 := by
  linarith [(h.allowance v).trans (decay_one h.thick.le h.clipped)]

theorem payment (v : s ≤ t) : 4*(D^t)^2 * τ < decay b s * L :=
  h.price.trans_le (mul_le_mul_of_nonneg_right
    (decay_le h.thick.le h.clipped v) h.freq.le)

end Budget

end QIso.Returns

