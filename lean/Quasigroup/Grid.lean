import Quasigroup.Cube
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! The complete three-partite grid inequality by three finite Jensen steps. -/
namespace QIso.Fourier
open Finset
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem mean_pow [Nonempty A] {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) (n : ℕ) :
    mean f ^ n ≤ mean (fun a => f a ^ n) := by
  let w := (Fintype.card A : ℝ)⁻¹
  have hc : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∑ _a : A, w = 1 := by simp [w, nsmul_eq_mul, ne_of_gt hc]
  have h := (convexOn_pow (𝕜 := ℝ) n).map_sum_le (w := fun _ => w) (p := f)
    (fun _ _ => by unfold w; positivity) hw (fun a _ => hf a)
  simp only [smul_eq_mul, w, inv_mul_eq_div, ← sum_div] at h
  exact h

variable (I : Type*) [Fintype I] [DecidableEq I]

theorem mean_array (f : A → ℝ) :
    mean (fun a : I → A => ∏ i, f (a i)) = mean f ^ Fintype.card I := by
  rw [mean, ← Fintype.prod_sum (κ := fun _ : I => A) (fun _ x => f x), Fintype.card_fun]
  simp only [mean, prod_const, card_univ, div_pow, Nat.cast_pow]

theorem stretch [Nonempty A] [Nonempty B]
    (f : A → B → C → ℝ) (hf : ∀ a b c, 0 ≤ f a b c) :
    (mean (fun a => mean (fun b => mean (f a b)))) ^ Fintype.card I ≤
      mean (fun s : I → C => mean (fun a => mean (fun b => ∏ i, f a b (s i)))) := by
  rw [mean_permute (fun (s : I → C) a b => ∏ i, f a b (s i))]
  refine (mean_pow (fun a => mean_nonneg fun b => mean_nonneg (hf a b)) _).trans ?_
  refine mean_le fun a => (mean_pow (fun b => mean_nonneg (hf a b)) _).trans ?_
  exact mean_le fun b => (mean_array I (f a b)).ge

theorem grid [Nonempty A] [Nonempty B] [Nonempty C]
    (f : A → B → C → ℝ) (hf : ∀ a b c, 0 ≤ f a b c) :
    (mean (fun a => mean (fun b => mean (f a b)))) ^ (Fintype.card I ^ 3) ≤
    mean (fun x : I → A => mean (fun y : I → B => mean (fun z : I → C =>
      ∏ i, ∏ j, ∏ k, f (x i) (y j) (z k)))) := by
  let n := Fintype.card I
  have h₁ := stretch I f hf
  let g (z : I → C) (a : A) (b : B) := ∏ k, f a b (z k)
  have hg (z : I → C) (a : A) (b : B) : 0 ≤ g z a b :=
    prod_nonneg fun _ _ => hf _ _ _
  have h₂ := stretch I g hg
  have h₃ := stretch I (fun (y : I → B) z a => ∏ j, g z a (y j))
    (fun _ _ _ => prod_nonneg fun _ _ => hg _ _ _)
  have hp := mean_nonneg (fun a => mean_nonneg fun b => mean_nonneg (hf a b))
  rw [show Fintype.card I ^ 3 = n*n*n by unfold n; ring, pow_mul, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h₁ n).trans h₂) n).trans h₃

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem additive_grid (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    mean f ^ (Fintype.card I ^ 3) ≤
    mean (fun x : I → G => mean (fun y : I → G => mean (fun z : I → G =>
      ∏ t : I × I × I, f (x t.1 + y t.2.1 + z t.2.2)))) := by
  have he (x y : G) : mean (fun z => f (x+y+z)) = mean f :=
    mean_comp (Equiv.addLeft (x+y)) f
  have h := grid I (fun x y z => f (x+y+z)) (fun _ _ _ => hf _)
  simp only [he, mean_const] at h
  simpa only [Fintype.prod_prod_type] using h

end
end QIso.Fourier
