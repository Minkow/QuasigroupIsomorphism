import Quasigroup.EnergyDeficit

/-! Quantitative concentration for an arbitrary finite set. The same coset controls the geometric mean of the ambient and sample losses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A]
  (S : Finset A)

variable (B : Scale A)

def lossFactor (δ : ℝ) := (8/(3*δ)) * (4096*(2/δ)^10)^B.factor

theorem loss_pos {δ : ℝ} (q : 0 < δ) : 0 < lossFactor B δ := by
  unfold lossFactor; positivity

theorem concentrate {δ : ℝ} (p : S.Nonempty) (q : 0 < δ) (e : δ*num S^3 ≤ power S) :
    ∃ H : AddSubgroup A, ∃ x ∈ S,
      num S * Nat.card H ≤ lossFactor B δ * num (cut S H x)^2 := by
  obtain ⟨y,_,j,a,h⟩ := bsg S p q e
  let C := piece S (δ/2) y
  have n : 0 < num S := num_pos.mpr p
  have v : 0 < num C := lt_of_lt_of_le (by positivity) a
  letI : Nonempty C := nonempty_coe_sort.mpr (num_pos.mp v)
  obtain ⟨H,x,t,r⟩ := local_piece C B (by positivity) h
  have b : num S ≤ 8/(3*δ)*num C := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [show 3*δ*num S/8 ≤ num C from a]
  have l : num (cut C H x) ≤ num (cut S H x) := num_mono (filter_subset_filter _ j)
  refine ⟨H,x,j t,?_⟩
  apply (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (Nat.card H))).trans
  rw [mul_assoc,lossFactor,mul_assoc]
  refine mul_le_mul_of_nonneg_left (r.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (num_zero _) l 2) (by positivity)

omit [Fintype A] in
theorem cut_le (H : AddSubgroup A) (x : A) : num (cut S H x) ≤ num S :=
  num_mono (subset S H x)

omit [Fintype A] in
theorem cut_pos (H : AddSubgroup A) {x : A} (v : x ∈ S) : 0 < num (cut S H x) :=
  num_pos.mpr ⟨x,mem_filter.mpr ⟨v,by simp⟩⟩

theorem both (H : AddSubgroup A) {x : A} (v : x ∈ S) {R : ℝ}
    (e : num S * Nat.card H ≤ R * num (cut S H x)^2) :
    num S ≤ R*num (cut S H x) ∧ (Nat.card H : ℝ) ≤ R*num (cut S H x) := by
  have a := cut_pos S H v
  have b := cut_le S H x
  have c := coset_bound S H x
  rw [pow_two,← mul_assoc] at e
  constructor
  · exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left c (num_zero _)).trans e) a
  · apply le_of_mul_le_mul_right _ a
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)).trans e

end QIso.Energy

