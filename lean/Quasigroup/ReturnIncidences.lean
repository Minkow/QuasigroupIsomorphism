import Quasigroup.ReturnCounts

/-! Two incidence counts for the same popular sums. Squaring the full convolution gives the ordinary additive energy. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Returns
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [Fintype X]
  (A : Finset X) (f g : X → ℝ)

omit [Fintype X] in
theorem push_ind (B : Finset X) (x : X) :
    push A (ind B) x = freq (A ×ˢ B) sums x := by
  classical
  refine Eq.trans ?_ (layer A B (fun u v => u+v=x)).symm
  apply sum_congr rfl
  intro a _
  rw [show B.filter (fun v => a+v=x) = B.filter (fun v => v=x-a) by
    ext v; simp [eq_sub_iff_add_eq,add_comm]]
  rw [num_sum]
  simp [ind,tag]

theorem square_counts : normSq (push A (ind A)) = power A := by
  rw [normSq,power_eq]
  simp only [push_ind,weight]

omit [Fintype X] in
theorem switch (B : Finset X) : push A (ind B) = push B (ind A) := by
  rw [← origin B,push_commutes,origin]

omit [Fintype X] in
theorem exposure (B T : Finset X) :
    ∑ w ∈ T, push A (ind B) w = ∑ b ∈ B, num (nextTo A T b) := by
  classical
  rw [switch]
  simp only [push_ind]
  exact (freq_sum _ _ _).trans (layer B A (fun u v => u+v ∈ T))

omit [AddCommGroup X] in
theorem support_mass (T : Finset X) :
    (∑ w ∈ T, f w)^2 ≤ num T * normSq f := by
  have v := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,num_const,mul_one] at v
  exact v.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (num_zero T))

omit [Fintype X] in
theorem dominate {B C : Finset X} (v : B ⊆ C) {D : ℝ} (z : 0 ≤ D)
    (h : ∀ x, f x ≤ D * ind C x) (x : X) :
    push B f x ≤ D * push C (ind C) x := by
  rw [push,push,mul_sum]
  apply (sum_le_sum (s := B) (fun b _ => h (x-b))).trans
  exact sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => mul_nonneg z (pos _))

end QIso.Returns

