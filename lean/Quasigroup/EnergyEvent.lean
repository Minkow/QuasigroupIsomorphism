import Quasigroup.EnergyGrid

/-! Finite events, conditioning and a pigeonhole estimate including zero-probability labels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Energy
open Finset Fourier
universe u v w t
variable {A : Type u} [Fintype A] {B : Type v} [Fintype B]
  {I : Type w} [Fintype I] [DecidableEq I]

def tag (p : Prop) : ℝ := if p then 1 else 0

theorem pos (p : Prop) : 0 ≤ tag p := by unfold tag; split <;> norm_num
theorem cap (p : Prop) : tag p ≤ 1 := by unfold tag; split <;> norm_num

theorem mono {p q : Prop} (h : p → q) : tag p ≤ tag q := by
  by_cases t : p
  · simp [tag,t,h t]
  exact (show tag p = 0 from if_neg t).trans_le (pos q)

theorem joint (p q : Prop) : tag p * tag q = tag (p ∧ q) := by
  by_cases h : p <;> simp [tag,h]

theorem all_tag (p : A → Prop) : ∏ x, tag (p x) = tag (∀ x, p x) := by
  unfold tag
  rw [Fintype.prod_boole]
  split <;> simp_all

theorem some_tag {p : Prop} {q : A → Prop} (h : p → ∃ x, q x) :
    tag p ≤ ∑ x, tag (q x) := by
  by_cases t : p
  · obtain ⟨x,v⟩ := h t
    exact (mono fun _ => v).trans (single_le_sum (f := fun y => tag (q y))
      (fun _ _ => pos _) (mem_univ x))
  exact (show tag p = 0 from if_neg t).trans_le (sum_nonneg fun _ _ => pos _)

theorem pigeon [Nonempty B] {p : A → Prop} {q : B → A → Prop}
    (h : ∀ x, p x → ∃ y, q y x) :
    ∃ y, density p / Fintype.card B ≤ density (q y) := by
  have b : 0 < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have base : density p ≤ ∑ y, density (q y) :=
    (mean_le fun x => some_tag (q := fun y => q y x) (h x)).trans_eq
      (mean_sum fun x y => tag (q y x))
  have t : ∑ _ : B, density p / (Fintype.card B : ℝ) ≤ ∑ y, density (q y) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ b.ne'] using base
  obtain ⟨y,_,a⟩ := exists_le_of_sum_le univ_nonempty t
  exact ⟨y,a⟩

theorem one [Nonempty A] (g : A → ℝ) : ∃ x, mean g ≤ g x := by
  have b : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have t : ∑ _ : A, mean g ≤ ∑ x, g x := by
    rw [sum_const,card_univ,nsmul_eq_mul,mean,mul_div_cancel₀ _ b.ne']
  obtain ⟨x,_,a⟩ := exists_le_of_sum_le univ_nonempty t
  exact ⟨x,a⟩

theorem mass (p : A → Prop) : 0 ≤ density p := mean_nonneg fun _ => pos _

end QIso.Energy

