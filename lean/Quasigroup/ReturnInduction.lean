import Quasigroup.ReturnHalf

/-! Close the pruning induction for every positive length up to t. The two uses of the multiplicity bound are summed with their actual exponents. -/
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

variable (u : Low A K t τ)
include h r u

theorem step (p : 1 ≤ s) (q : s < t) (y : Controlled A K t s D L) :
    Controlled A K t (s+1) D L := by
  have z := zero_le_one.trans h.big
  have v : ∑ w ∈ hot A (sumsAt A K s) K, push A (good A K s) w ≤
      D^t * hits A (sumsAt A K s) (hot A (sumsAt A K s) K) := by
    rw [hits,mul_sum]
    exact sum_le_sum fun x _ => push_le _ _ _ (bounded A K h.limit h.base r p q.le) x
  have n := (infrequent h r u p q y).le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rough A K s) h.freq.le) (num_zero A))
  unfold Controlled at y ⊢
  rw [count_all,pow_succ']
  refine (add_le_add (mul_le_mul_of_nonneg_left y (num_zero A))
    (v.trans (mul_le_mul_of_nonneg_left n z))).trans_eq ?_
  push_cast
  ring

theorem controlled (p : 1 ≤ s) (q : s ≤ t) : Controlled A K t s D L := by
  induction s,p using Nat.le_induction with
  | base =>
    rw [Controlled,none_omitted A K h.limit]
    have d := zero_le_one.trans h.big
    have e := h.freq
    exact mul_nonneg (by positivity) (pow_nonneg (num_zero A) _)
  | succ i v ih => exact step h r u v q (ih ((Nat.le_succ _).trans q))

theorem main (p : 1 ≤ s) (q : s ≤ t) :
    num A^s ≤ 2*∑ x, good A K s x ∧
    num A^s ≤ 2*D^t*num (sumsAt A K s) ∧
    num A ≤ num (sumsAt A K s) ∧ num (sumsAt A K s) ≤ num A^s ∧
    (s < t → hits A (sumsAt A K s) (hot A (sumsAt A K s) K) <
      L*num (sumsAt A K s)*num A) := by
  have y := controlled h r u p q
  exact ⟨enough h q y,mass h r p q y,full_size h r p q y,rough _ _ _,
    fun e => infrequent h r u p e y⟩

theorem last (p : 1 ≤ t) : num A^t ≤ 2*D^t*num (sumsAt A K t) :=
  (main h r u p le_rfl).2.1

end QIso.Returns

