import Quasigroup.Digits

/-! Leave-one-out counting. All subset sums of the indispensable
occurrences are distinct, even in a group of composite exponent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy
variable {I G Ω : Type*} [AddCommGroup G] [Fintype Ω]

def other (X : I → G) (i : I) := AddSubgroup.closure (X '' {i}ᶜ)

def tick (X : I → G) (i : I) : ℝ := if X i ∈ other X i then 0 else 1

theorem subset_sums (X : I → G) (S T : Finset I)
    (hS : ∀ i ∈ S, X i ∉ other X i) (he : ∑ i ∈ S, X i = ∑ i ∈ T, X i) :
    S ⊆ T := by
  intro i hi
  by_contra ht
  have hm (j : I) (hj : j ≠ i) : X j ∈ other X i :=
    AddSubgroup.subset_closure ⟨j,hj,rfl⟩
  have h₁ : ∑ j ∈ S.erase i, X j ∈ other X i :=
    (other X i).sum_mem fun j h => hm j (mem_erase.mp h).1
  have h₂ : ∑ j ∈ T, X j ∈ other X i :=
    (other X i).sum_mem fun j h => hm j (by rintro rfl; contradiction)
  have hh := (other X i).sub_mem h₂ h₁
  rw [← he,← add_sum_erase _ X hi,add_sub_cancel_right] at hh
  exact hS i hi hh

variable [Fintype I] [Fintype G]

theorem essential_count (X : I → G) :
    2^(univ.filter fun i => X i ∉ other X i).card ≤ Fintype.card G := by
  let S := univ.filter fun i => X i ∉ other X i
  let f (T : Finset I) := ∑ i ∈ T, X i
  have h (T : Finset I) (ht : T ∈ S.powerset) (i : I) (hi : i ∈ T) :
      X i ∉ other X i := (mem_filter.mp (mem_powerset.mp ht hi)).2
  have inj : Set.InjOn f ↑S.powerset :=
    fun A hA B hB e => Subset.antisymm (subset_sums X A B (h A hA) e)
      (subset_sums X B A (h B hB) e.symm)
  have he := card_le_univ (S.powerset.image f)
  rw [card_image_of_injOn inj,card_powerset] at he
  exact he

theorem tick_sum (X : I → G) :
    ∑ i, tick X i ≤ Real.logb 2 (Fintype.card G) := by
  have h := essential_count X
  have h' : (2:ℝ)^(univ.filter fun i => X i ∉ other X i).card ≤ Fintype.card G :=
    by exact_mod_cast h
  have ht := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h'
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at ht
  have e : ∑ i, tick X i = ∑ _i ∈ univ.filter (fun i => X i ∉ other X i), (1:ℝ) := by
    rw [sum_filter]
    simp only [tick,ite_not]
  rw [e,sum_const,nsmul_eq_mul,mul_one]
  simpa using ht

omit [Fintype I] [Fintype G] in
theorem tick_permute (X : I → G) (e : Equiv.Perm I) (i : I) :
    tick (X ∘ e) i = tick X (e i) := by
  have h : (X ∘ e) '' {i}ᶜ = X '' {e i}ᶜ := by
    ext g
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨e j,fun he => hj (e.injective he),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      refine ⟨e.symm j,?_,by simp⟩
      intro hh
      apply hj
      exact (e.symm_apply_eq.mp hh)
  rw [tick,other,h]
  rfl

variable [DecidableEq I]
namespace Law

theorem iid_permute (μ : Law Ω) (e : Equiv.Perm I) (f : (I → Ω) → ℝ) :
    (μ.iid I).avg (fun w => f (w ∘ e)) = (μ.iid I).avg f := by
  let E : (I → Ω) ≃ (I → Ω) :=
    { toFun w := w ∘ e
      invFun w := w ∘ e.symm
      left_inv := by intro x; funext i; simp
      right_inv := by intro x; funext i; simp }
  have he (w : I → Ω) : (μ.iid I).p w = (μ.iid I).p (E w) :=
    Fintype.prod_equiv e.symm _ _ fun i => by simp [E]
  exact average_equiv _ _ E he f

omit [Fintype G] in
theorem tick_exchange (μ : Law Ω) (X : Ω → G) (i j : I) :
    (μ.iid I).avg (fun w => tick (X ∘ w) i) = (μ.iid I).avg (fun w => tick (X ∘ w) j) := by
  let e := Equiv.swap i j
  rw [← μ.iid_permute e (fun w => tick (X ∘ w) i)]
  apply avg_congr
  intro w
  exact (tick_permute (X ∘ w) e i).trans (by simp [e])

theorem tick_avg (μ : Law Ω) (X : Ω → G) (i : I) :
    (Fintype.card I:ℝ) * (μ.iid I).avg (fun w => tick (X ∘ w) i) ≤
      Real.logb 2 (Fintype.card G) := by
  have h := (μ.iid I).avg_bound (fun w => tick_sum (X ∘ w))
  rw [avg_sum (f := fun j w => tick (X ∘ w) j)] at h
  simp_rw [μ.tick_exchange X _ i] at h
  simpa using h

end Law
end QIso.Entropy
