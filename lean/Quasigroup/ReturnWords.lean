import Quasigroup.ReturnRows

/-! The number of recorded words is a dynamic program. Append a first letter, then reject exactly the words with a popular total. The remaining suffix was already recorded. -/
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) {W l d p s : ℕ}

def weightAt : ℕ → X → ℕ
  | 0, x => if x = 0 then 1 else 0
  | j+1, x => if x ∈ hot A (sumsAt A K j) K then 0
      else ∑ a ∈ A, weightAt j (x-a)

noncomputable section

def good (s : ℕ) (x : X) : ℝ := weightAt A K s x
def omitted (s : ℕ) := num A^s - ∑ x, good A K s x

theorem init : good A K 0 = ind ({0} : Finset X) := by
  funext x
  by_cases u : x = 0 <;> simp [good,weightAt,ind,tag,u]

theorem next (j : ℕ) (x : X) : good A K (j+1) x =
    if x ∈ hot A (sumsAt A K j) K then 0 else push A (good A K j) x := by
  by_cases h : x ∈ hot A (sumsAt A K j) K <;> simp [good,weightAt,h,push]

theorem good_nn (s : ℕ) (x : X) : 0 ≤ good A K s x := Nat.cast_nonneg _

theorem good_le (s : ℕ) (x : X) : good A K s x ≤ raw A s x := by
  induction s generalizing x with
  | zero => rw [init]; exact le_refl _
  | succ s ih =>
    rw [next]
    split
    · exact raw_nn _ _ _
    exact sum_le_sum (s := A) fun a _ => ih (x-a)

theorem start (h : 1 < K) : good A K 1 = ind A := by
  funext x
  rw [next,init,origin]
  have v : x ∉ hot A (sumsAt A K 0) K := by
    have y := choice_count A (sumsAt A K 0) x
    rw [sumsAt,origin,eq_comm] at y
    rw [sumsAt,in_hot]
    have t : num (first A {0} x) ≤ 1 := y.trans_le (cap _)
    have z : (first A {0} x).card ≤ 1 := by unfold num at t; exact_mod_cast t
    omega
  rw [if_neg v]

theorem none_omitted (h : 1 < K) : omitted A K 1 = 0 := by
  rw [omitted,start A K h,sum_ind,pow_one,sub_self]

theorem count_all (j : ℕ) :
    omitted A K (j+1) = num A * omitted A K j +
      ∑ w ∈ hot A (sumsAt A K j) K, push A (good A K j) w := by
  have t : ∑ x, good A K (j+1) x +
      ∑ w ∈ hot A (sumsAt A K j) K, push A (good A K j) w =
        num A * ∑ x, good A K j x := by
    rw [← push_sum]
    let U := hot A (sumsAt A K j) K
    have u : univ.filter (fun x => x ∈ U) = hot A (sumsAt A K j) K := by ext; simp [U]
    conv_lhs => rhs; rw [← u,sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [next]
    change (if x ∈ U then 0 else _) + (if x ∈ U then _ else 0) = _
    split <;> simp
  rw [omitted,omitted,pow_succ']
  linarith

end

end QIso.Returns

