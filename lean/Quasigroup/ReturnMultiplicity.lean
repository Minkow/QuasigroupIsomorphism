import Quasigroup.ReturnWords

/-! The recorded count is supported on the rare sums. Each new first letter costs the actual fiber bound, independently of the number of admissible suffixes. -/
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

def Regular (D b : ℝ) (t : ℕ) :=
  ∀ i, 1 ≤ i → i < t → Stable A (sumsAt A K i) K D b

omit [DecidableEq X] [Fintype X] in
theorem push_le (f : X → ℝ) (v : ∀ x, f x ≤ D*ind B x) (x : X) :
    push A f x ≤ D*push A (ind B) x := by
  rw [push,push,mul_sum]
  exact sum_le_sum fun a _ => v (x-a)

theorem extend (h : Stable A (sumsAt A K s) K D b)
    (k : 0 ≤ D) (v : ∀ x, good A K s x ≤ D^s * ind (sumsAt A K s) x) (x : X) :
    good A K (s+1) x ≤ D^(s+1)*ind (sumsAt A K (s+1)) x := by
  rw [next,sumsAt]
  split
  · exact mul_nonneg (pow_nonneg k _) (pos _)
  next u =>
    have y := push_le A _ _ v x
    rw [choice_count] at y
    refine y.trans ?_
    rw [pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg k _)
    by_cases e : 0 < (first A (sumsAt A K s) x).card
    · have m := (in_rare _ _ _).mpr ⟨e,not_le.mp (mt (in_hot _ _ _).mpr u)⟩
      rw [ind_at m,mul_one]
      exact h.few x m
    rw [num,Nat.eq_zero_of_not_pos e,Nat.cast_zero]
    exact mul_nonneg k (pos _)

theorem multiplicity (k : 1 < K) (z : 1 ≤ D) (h : Regular A K D b t)
    (p : 1 ≤ s) (q : s ≤ t) (x : X) :
    good A K s x ≤ D^s*ind (sumsAt A K s) x := by
  induction s,p using Nat.le_induction generalizing x with
  | base =>
    rw [start A K k,one A K k,pow_one]
    exact le_mul_of_one_le_left (pos _) z
  | succ i u ih =>
    exact extend _ _ (h i u q) (zero_le_one.trans z)
      (ih ((Nat.le_succ _).trans q)) x

theorem bounded (k : 1 < K) (z : 1 ≤ D) (h : Regular A K D b t)
    (p : 1 ≤ s) (q : s ≤ t) (x : X) :
    good A K s x ≤ D^t*ind (sumsAt A K s) x :=
  (multiplicity _ _ k z h p q x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ z q) (pos _))

theorem total_bound (v : ∀ x, good A K s x ≤ E*ind (sumsAt A K s) x) :
    ∑ x, good A K s x ≤ E*num (sumsAt A K s) :=
  (sum_le_sum fun x _ => v x).trans_eq (by rw [← mul_sum,sum_ind])

end QIso.Returns

