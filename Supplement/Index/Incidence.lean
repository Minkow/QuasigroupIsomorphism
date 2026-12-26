import Supplement.Recognition.LinearShear

/-!
# A rank bound for a doubly transitive incidence relation

A nonconstant column suffices. The incidence matrix has constant
diagonal and constant off-diagonal in its row Gram matrix. Comparing
two rows of a putative relation forces all coefficients to agree.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Linear
open Module
universe u v w

variable {I : Type u} {B : Type v} [Finite I] [Finite B]

theorem incidence (R : I → B → Prop)
    {i₀ j₀ : I} {b₀ : B} (yes : R i₀ b₀) (no : ¬ R j₀ b₀)
    (pairs : ∀ i j : I, i ≠ j → ∃ e : B ≃ B,
      ∀ b, (R i (e b) ↔ R i₀ b) ∧ (R j (e b) ↔ R j₀ b)) :
    Nat.card I ≤ Nat.card B := by
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite B
  let c (i : I) (b : B) : ℚ := if R i b then 1 else 0
  have pos (i : I) (b : B) : 0 ≤ c i b := by unfold c; split <;> simp
  let r := ∑ b, c i₀ b * c i₀ b
  let s := ∑ b, c i₀ b * c j₀ b
  have diff : s < r := by
    apply Finset.sum_lt_sum
    · intros b _
      unfold c
      split <;> split <;> simp
    exact ⟨b₀,Finset.mem_univ _,by simp [c,yes,no]⟩
  have ne : i₀ ≠ j₀ := fun h => no (h ▸ yes)
  letI : Nontrivial I := ⟨i₀,j₀,ne⟩
  have gram (i j : I) :
      ∑ b, c i b * c j b = if j = i then r else s := by
    by_cases h : j = i
    · subst j
      obtain ⟨k,hk⟩ := exists_ne i
      obtain ⟨e,f⟩ := pairs i k hk.symm
      rw [if_pos rfl,←Equiv.sum_comp e (fun b => c i b * c i b)]
      exact Finset.sum_congr rfl fun b _ => by simp only [c,(f b).1]
    obtain ⟨e,f⟩ := pairs i j (Ne.symm h)
    rw [if_neg h,←Equiv.sum_comp e (fun b => c i b * c j b)]
    exact Finset.sum_congr rfl fun b _ => by simp only [c,(f b).1,(f b).2]
  let F : (I → ℚ) →ₗ[ℚ] (B → ℚ) := {
    toFun a b := ∑ i, c i b * a i
    map_add' a d := by ext; simp [mul_add,Finset.sum_add_distrib]
    map_smul' x a := by ext; simp [Finset.mul_sum,mul_left_comm] }
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro a h
    have rel (i : I) : (r-s) * a i + ∑ j, s * a j = 0 := by
      calc
        _ = ∑ j, ((if j = i then r else s) * a j) := by
          have one : (r-s) * a i = ∑ j, if j = i then (r-s) * a j else 0 := by simp
          rw [one,←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          split <;> ring
        _ = ∑ j, ∑ b, c i b * (c j b * a j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [←gram,Finset.sum_mul]
          simp only [mul_assoc]
        _ = ∑ b, c i b * F a b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
        _ = 0 := by simp [h]
    have same (i : I) : a i = a i₀ := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr diff.ne')
      exact add_right_cancel ((rel i).trans (rel i₀).symm)
    have t : 0 < ∑ i, c i b₀ := Finset.sum_pos'
      (fun _ _ => pos _ _) ⟨i₀,Finset.mem_univ _,by simp [c,yes]⟩
    have z : (∑ i, c i b₀) * a i₀ = 0 := by
      rw [Finset.sum_mul]
      exact (Finset.sum_congr rfl fun i _ => congrArg (c i b₀ * ·) (same i).symm).trans
        (congrFun h b₀)
    exact funext fun i => (same i).trans ((mul_eq_zero.mp z).resolve_left t.ne')
  have d := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [finrank_pi,Nat.card_eq_fintype_card] using d

end QIso.Supplement.Index.Linear
