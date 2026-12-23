import Supplement.CentralizerCount

/-!
# Separating simultaneous eigenvectors

Each pair may be separated by a different operator. No splitting
hypothesis or semisimplicity of the operators is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module
universe u v w
variable {I : Type u} {K : Type v} [Field K] {M : Type w} [AddCommGroup M] [Module K M]

theorem simultaneous (v : I → M) (nz : ∀ i, v i ≠ 0)
    (sep : ∀ i j, i ≠ j → ∃ (L : End K M) (c : I → K),
      (∀ k, L (v k) = c k • v k) ∧ c i ≠ c j) : LinearIndependent K v := by
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro f e
    have van (i : I) (hi : i ∈ s) : f i = 0 := by
      obtain ⟨L,c,h,hc⟩ := sep i j (by rintro rfl; contradiction)
      let d (k : I) := f k * (c k - c j)
      have a : ∑ k ∈ insert j s, d k • v k = 0 := by
        calc
          _ = L (∑ k ∈ insert j s, f k • v k) - c j • ∑ k ∈ insert j s, f k • v k := by
            rw [map_sum,Finset.smul_sum,←Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro k _
            rw [map_smul,h,smul_smul,smul_smul,mul_comm (c j),←sub_smul,←mul_sub]
          _ = 0 := by rw [e,map_zero,smul_zero,sub_zero]
      rw [Finset.sum_insert hj,show d j = 0 by simp [d],zero_smul,zero_add] at a
      exact (mul_eq_zero.mp (ih d a i hi)).resolve_right (sub_ne_zero.mpr hc)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · rw [Finset.sum_insert hj,Finset.sum_eq_zero (fun k hk => by rw [van k hk,zero_smul]),
        add_zero] at e
      exact (smul_eq_zero.mp e).resolve_right (nz i)
    exact van i h

end QIso.Supplement
