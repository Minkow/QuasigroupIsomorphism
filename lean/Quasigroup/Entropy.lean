import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite entropy submodularity (§6)

We work on the support, with positive atom weights. No group or vector
space is assumed. For probability weights H is Shannon entropy in bits.
The four-term inequality also holds for weights of arbitrary total mass.

The proof counts the nonempty intersections within a common block.
It does not invoke any entropy inequalities as axioms.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace QIso.Entropy
universe u
variable {Ω : Type u} [Fintype Ω] (p : Ω → ℝ) (A D I J : Setoid Ω)

/-- Mass of the block containing x. -/
def mass (x : Ω) : ℝ := ∑ y, if A.r x y then p y else 0

def H : ℝ := -(∑ x, p x * Real.log (mass p A x)) / Real.log 2

theorem mass_pos (hp : ∀ x, 0 < p x) (x : Ω) : 0 < mass p A x := by
  unfold mass
  apply sum_pos'
  · intro i _
    split
    · exact (hp i).le
    · exact le_rfl
  · exact ⟨x, mem_univ _, by rw [if_pos (A.iseqv.refl x)]; exact hp x⟩

theorem mass_eq {x y : Ω} (h : A.r x y) : mass p A x = mass p A y := by
  apply sum_congr rfl
  intro z _
  have e : A.r x z ↔ A.r y z :=
    ⟨A.iseqv.trans (A.iseqv.symm h), A.iseqv.trans h⟩
  simp only [e]

/-- Change the order of summation over incidences x ~ u. -/
theorem exchange (f : Ω → ℝ) :
    (∑ x, f x * mass p A x) =
      ∑ u, p u * ∑ x, if A.r u x then f x else 0 := by
  unfold mass
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro x _
  have e : A.r x u ↔ A.r u x := ⟨A.iseqv.symm, A.iseqv.symm⟩
  simp only [e, mul_ite, mul_zero, mul_comm]

/-- Total conditional mass of a joint block is one if occupied and
zero otherwise. The statement here includes the common-block test. -/
theorem cell (hp : ∀ x, 0 < p x)
    (meet : ∀ x y, I.r x y ↔ A.r x y ∧ D.r x y)
    (left : ∀ x y, A.r x y → J.r x y) (right : ∀ x y, D.r x y → J.r x y)
    (u v : Ω) :
    (∑ x, if A.r u x ∧ D.r v x then p x / mass p I x else 0) ≤
      if J.r u v then 1 else 0 := by
  by_cases h : ∃ z, A.r u z ∧ D.r v z
  · obtain ⟨z, ha, hd⟩ := h
    have hj := J.iseqv.trans (left _ _ ha) (J.iseqv.symm (right _ _ hd))
    rw [if_pos hj]
    apply le_of_eq
    calc
      _ = ∑ x, (if I.r z x then p x else 0) / mass p I z := by
        apply sum_congr rfl
        intro x _
        have e : A.r u x ∧ D.r v x ↔ I.r z x := by
          rw [meet]
          exact ⟨fun k => ⟨A.iseqv.trans (A.iseqv.symm ha) k.1,
            D.iseqv.trans (D.iseqv.symm hd) k.2⟩,
            fun k => ⟨A.iseqv.trans ha k.1, D.iseqv.trans hd k.2⟩⟩
        simp only [e]
        split
        · rename_i hx
          rw [mass_eq p I hx]
        · rw [zero_div]
      _ = 1 := by
        rw [← sum_div]
        exact div_self (mass_pos p I hp z).ne'
  · push_neg at h
    have empty : ∀ x, ¬ (A.r u x ∧ D.r v x) := fun x hx => h x hx.1 hx.2
    simp only [if_neg (empty _), sum_const_zero]
    split <;> norm_num

/-- The sum of the numbers of occupied cells, weighted by the mass
of the second partition, is bounded by the common block's mass. -/
theorem row (hp : ∀ x, 0 < p x)
    (meet : ∀ x y, I.r x y ↔ A.r x y ∧ D.r x y)
    (left : ∀ x y, A.r x y → J.r x y) (right : ∀ x y, D.r x y → J.r x y)
    (u : Ω) :
    (∑ x, if A.r u x then p x / mass p I x * mass p D x else 0) ≤ mass p J u := by
  calc
    _ = ∑ x, (if A.r u x then p x / mass p I x else 0) * mass p D x := by
      simp only [ite_mul, zero_mul]
    _ = ∑ v, p v * ∑ x, if D.r v x then
          (if A.r u x then p x / mass p I x else 0) else 0 := exchange p D _
    _ ≤ mass p J u := by
      apply sum_le_sum
      intro v _
      have c := mul_le_mul_of_nonneg_left (cell p A D I J hp meet left right u v) (hp v).le
      simpa only [← ite_and, and_comm, mul_ite, mul_one, mul_zero] using c

def ratio (x : Ω) : ℝ :=
  (mass p A x * mass p D x) / (mass p I x * mass p J x)

theorem ratio_bound (hp : ∀ x, 0 < p x)
    (meet : ∀ x y, I.r x y ↔ A.r x y ∧ D.r x y)
    (left : ∀ x y, A.r x y → J.r x y) (right : ∀ x y, D.r x y → J.r x y) :
    (∑ x, p x * ratio p A D I J x) ≤ ∑ x, p x := by
  let f := fun x => p x / mass p I x * mass p D x / mass p J x
  calc
    _ = ∑ x, f x * mass p A x := by
      apply sum_congr rfl
      intro x _
      unfold f ratio
      ring
    _ ≤ ∑ x, p x := by
      rw [exchange]
      apply sum_le_sum
      intro u _
      apply mul_le_of_le_one_right (hp u).le
      calc
        _ = (∑ x, if A.r u x then p x / mass p I x * mass p D x else 0) /
            mass p J u := by
          rw [sum_div]
          apply sum_congr rfl
          intro x _
          split
          · rename_i hx
            unfold f
            rw [mass_eq p J (left _ _ hx)]
          · rw [zero_div]
        _ ≤ 1 := (div_le_one (mass_pos p J hp u)).mpr (row p A D I J hp meet left right u)

/-- Entropy of a joint label plus entropy of any common label. -/
theorem submodular (hp : ∀ x, 0 < p x)
    (meet : ∀ x y, I.r x y ↔ A.r x y ∧ D.r x y)
    (left : ∀ x y, A.r x y → J.r x y) (right : ∀ x y, D.r x y → J.r x y) :
    H p I + H p J ≤ H p A + H p D := by
  have h : (∑ x, p x * Real.log (ratio p A D I J x)) ≤ 0 := by
    calc
      _ ≤ ∑ x, p x * (ratio p A D I J x - 1) := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hp x).le
        exact Real.log_le_sub_one_of_pos (div_pos
          (mul_pos (mass_pos p A hp x) (mass_pos p D hp x))
          (mul_pos (mass_pos p I hp x) (mass_pos p J hp x)))
      _ ≤ 0 := by
        simp only [mul_sub, mul_one, sum_sub_distrib]
        exact sub_nonpos.mpr (ratio_bound p A D I J hp meet left right)
  have log_ratio (x : Ω) : Real.log (ratio p A D I J x) =
      Real.log (mass p A x) + Real.log (mass p D x) -
      (Real.log (mass p I x) + Real.log (mass p J x)) := by
    have ha := (mass_pos p A hp x).ne'
    have hd := (mass_pos p D hp x).ne'
    have hi := (mass_pos p I hp x).ne'
    have hj := (mass_pos p J hp x).ne'
    rw [ratio, Real.log_div (mul_ne_zero ha hd) (mul_ne_zero hi hj),
      Real.log_mul ha hd, Real.log_mul hi hj]
  simp_rw [log_ratio, mul_sub, mul_add] at h
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib] at h
  unfold H
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

end QIso.Entropy
