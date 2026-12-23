import Quasigroup.EnergyFrequency

/-! Select popular sums. The real energy agrees with the ordinary quadruple count and no summand can exceed the set size times its multiplicity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A]
  (S : Finset A)

def power : ℝ := addEnergy S S
def sums (t : A × A) := t.1+t.2
def weight := freq (S ×ˢ S) sums
def popularSums (r : ℝ) := common (S ×ˢ S) sums (r*num S)
def nextTo (T : Finset A) (x : A) := S.filter fun y => x+y ∈ T

theorem power_eq : power S = ∑ x, (weight S x)^2 := by
  rw [power,addEnergy_eq_sum_sq,Nat.cast_sum]
  exact sum_congr rfl fun _ _ => by rw [Nat.cast_pow]; rfl

omit [Fintype A] in
theorem weight_le (x : A) : weight S x ≤ num S := by
  apply num_inj Prod.fst
  · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  rintro ⟨u,v⟩ a ⟨y,z⟩ b e
  change u = y at e
  subst y
  have g : u+v = u+z := (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm
  exact Prod.ext rfl (add_left_cancel g)

theorem weight_total : ∑ x, weight S x = num S^2 :=
  (total (S ×ˢ S) sums).trans (by rw [num_product,pow_two])

theorem power_le : power S ≤ num S^3 := by
  rw [power_eq,show 3=2+1 by rfl,pow_succ,← weight_total,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (weight_le S x) (num_zero _)

omit [Fintype A] in
theorem power_pos (h : S.Nonempty) : 0 < power S :=
  Nat.cast_pos.mpr (addEnergy_pos h h)

theorem popularSize {r : ℝ} (p : S.Nonempty) :
    num (popularSums S r)*r ≤ num S := by
  apply le_of_mul_le_mul_right _ (num_pos.mpr p)
  rw [mul_assoc,← num_product]
  exact common_bound _ _ _

omit [Fintype A] in
theorem incidences (T : Finset A) :
    ∑ x ∈ T, weight S x = ∑ x ∈ S, num (nextTo S T x) :=
  (freq_sum (S ×ˢ S) sums T).trans (layer S S (fun x y => x+y ∈ T))

theorem energy_clip (r : ℝ) (q : 0 ≤ r) : power S ≤
    r*num S^3 + num S * ∑ x ∈ S, num (nextTo S (popularSums S r) x) := by
  have e : r*num S^3 = r*num S* ∑ x, weight S x := by rw [weight_total]; ring
  rw [power_eq,e,← incidences,popularSums,common,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have wt : 0 ≤ weight S x := num_zero _
  split
  next =>
    have p := mul_le_mul_of_nonneg_right (weight_le S x) wt
    nlinarith [mul_nonneg (mul_nonneg q (num_zero S)) wt]
  next h =>
    have h : weight S x ≤ r*num S := le_of_not_ge h
    nlinarith [mul_le_mul_of_nonneg_right h wt]

theorem popularDense {r : ℝ} (p : S.Nonempty) (q : 0 ≤ r)
    (e : 2*r*num S^3 ≤ power S) :
    r*num S^2 ≤ ∑ x ∈ S, num (nextTo S (popularSums S r) x) := by
  apply le_of_mul_le_mul_left _ (num_pos.mpr p)
  linarith [energy_clip S r q]

end QIso.Energy

