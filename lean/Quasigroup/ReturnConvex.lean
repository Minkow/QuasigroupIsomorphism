import Quasigroup.EnergyPopular

/-! Squared norms of consecutive convolutions are log-convex. An initial lower bound on the ratio propagates one step at a time, without rounding the length to a power of two. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [Fintype X]
  (A : Finset X) (f g : X → ℝ)

def push (x : X) := ∑ a ∈ A, f (x-a)
def pull (x : X) := ∑ a ∈ A, f (x+a)
def normSq := ∑ x, f x ^ 2

omit [AddCommGroup X] in
theorem norm_nn : 0 ≤ normSq f := sum_nonneg (fun _ _ => sq_nonneg _)

theorem adjoint :
    ∑ x, push A f x * g x = ∑ x, f x * pull A g x := by
  simp only [push,pull,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := univ) (t := A)]
  refine sum_congr rfl fun a _ => Fintype.sum_equiv (Equiv.subRight a) _ _ (fun x => ?_)
  change f (x-a)*g x = f (x-a)*g (x-a+a)
  rw [sub_add_cancel]

omit [Fintype X] in
theorem normal : pull A (push A f) = push A (pull A f) := by
  funext x
  simp only [pull,push]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  congr 1
  abel

theorem same_norm : normSq (push A f) = normSq (pull A f) := by
  simp only [normSq,pow_two]
  rw [adjoint,normal,← adjoint A (pull A f) f]
  apply sum_congr rfl
  exact fun _ _ => mul_comm _ _

theorem convex :
    normSq (push A f)^2 ≤ normSq f * normSq (push A (push A f)) := by
  have h : normSq (push A f) = ∑ x, f x * pull A (push A f) x := by
    simpa only [normSq,pow_two] using adjoint A f (push A f)
  rw [h,same_norm A (push A f)]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

theorem propagate {c : ℝ} (b : c * normSq f ≤ normSq (push A f)) :
    c * normSq (push A f) ≤ normSq (push A (push A f)) := by
  have t := convex A f
  rcases (norm_nn f).eq_or_lt with y|y
  · rw [← y,zero_mul] at t
    have v : normSq (push A f) = 0 := by nlinarith
    rw [v,mul_zero]
    exact norm_nn _
  apply le_of_mul_le_mul_left _ y
  rw [show normSq f * (c * normSq (push A f)) = c*normSq f * normSq (push A f) by ring]
  exact (mul_le_mul_of_nonneg_right b (norm_nn _)).trans (by rw [← sq]; exact t)

def steps : ℕ → X → ℝ
  | 0 => f
  | j+1 => push A (steps j)

theorem lower {c : ℝ} (q : 0 ≤ c) (b : c * normSq f ≤ normSq (push A f)) (s : ℕ) :
    c^s * normSq f ≤ normSq (steps A f s) := by
  have h (j : ℕ) : c * normSq (steps A f j) ≤ normSq (steps A f (j+1)) := by
    induction j with
    | zero => exact b
    | succ j ih => exact propagate _ _ ih
  induction s with
  | zero => simp [steps]
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih q).trans (h i)

end QIso.Returns

