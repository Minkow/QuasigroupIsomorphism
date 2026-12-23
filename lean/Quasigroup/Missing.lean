import Quasigroup.Pattern

/-! The counting obstruction: few arrays imply small binary prediction loss.
The missing array is never needed by the construction. -/
namespace QIso.Fourier
open Finset
noncomputable section
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]

def bit (u : G → Bool) (x : G) : ℝ := if u x then 1 else 0
def uncertainty (g : G → ℝ) (x : G) := min (g x) (1 - g x)
def pattern (u : G → Bool) (a : Arrays I G) (i : Triple I) := u (cell a i)

omit [Fintype G] [AddCommGroup G] in
theorem bit_range (u : G → Bool) (x : G) : bit u x ∈ Set.Icc (0:ℝ) 1 := by
  unfold bit
  split <;> simp

theorem miss_prob (u : G → Bool) (b : Triple I → Bool)
    (hm : ∀ a, pattern u a ≠ b) : prob b (bit u) = 0 := by
  have h (a : Arrays I G) : (∏ j, coin (b j) (bit u (cell a j))) = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hm a)
    change u (cell a i) ≠ b i at hi
    refine prod_eq_zero (mem_univ i) ?_
    unfold coin bit
    cases h₁ : u (cell a i) <;> cases h₂ : b i <;> simp_all
  exact (mean_congr h).trans (mean_const _)

theorem prob_lower (b : Triple I → Bool) {g : G → ℝ} (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    mean (uncertainty g) ^ (Fintype.card I ^ 3) ≤ prob b g := by
  have hn (x : G) : 0 ≤ uncertainty g x := le_min (hg x).1 (sub_nonneg.mpr (hg x).2)
  refine (additive_grid I _ hn).trans ?_
  unfold prob
  rw [mean_prod]
  refine mean_le fun x => ?_
  rw [mean_prod]
  refine mean_le fun y => mean_le fun z => prod_le_prod (fun j _ => hn _) ?_
  intro i _
  unfold cell coin
  dsimp
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem missing (u : G → Bool) (b : Triple I → Bool)
    (hm : ∀ a, pattern u a ≠ b) {g : G → ℝ} (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) (hc : cube (liftR (bit u - g)) ≤ r^8) :
    mean (uncertainty g) ^ (Fintype.card I ^ 3) ≤ (Fintype.card I : ℝ)^3 * r := by
  have h := pattern_error b (bit_range u) hg hr hc
  rw [miss_prob u b hm, zero_sub, abs_neg] at h
  exact (prob_lower b hg).trans ((le_abs_self _).trans h)

theorem few_arrays (I : Type*) [Fintype I] [DecidableEq I] (u : G → Bool)
    (hn : (univ.image (pattern (I := I) u)).card < 2 ^ (Fintype.card I ^ 3))
    {g : G → ℝ} (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) (hc : cube (liftR (bit u - g)) ≤ r^8) :
    mean (uncertainty g) ^ (Fintype.card I ^ 3) ≤ (Fintype.card I : ℝ)^3 * r := by
  have hs : ¬ Function.Surjective (pattern (I := I) u) := by
    intro he
    rw [image_univ_of_surjective he, card_univ, Fintype.card_fun, Fintype.card_bool] at hn
    simp only [Triple, Fintype.card_prod, pow_succ, pow_zero, one_mul, mul_assoc, lt_self_iff_false] at hn
  unfold Function.Surjective at hs
  push_neg at hs
  obtain ⟨b,hb⟩ := hs
  exact missing u b hb hg hr hc

end
end QIso.Fourier
