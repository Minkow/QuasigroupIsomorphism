import Quasigroup.Grid

/-! The bipartite grid inequality and a fourth moment for a single rectangle. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Energy
open Finset Fourier
universe u v w t
variable {A : Type u} [Fintype A] {B : Type v} [Fintype B]
  {I : Type w} [Fintype I] [DecidableEq I]

theorem stripe [Nonempty A] (g : A → B → ℝ) (p : ∀ x y, 0 ≤ g x y) :
    mean (fun x => mean (g x)) ^ Fintype.card I ≤
      mean (fun y : I → B => mean (fun x => ∏ j, g x (y j))) := by
  rw [mean_comm (fun (y : I → B) x => ∏ j, g x (y j))]
  exact (mean_pow (fun x => mean_nonneg (p x)) _).trans_eq
    (mean_congr fun x => (mean_array I (g x)).symm)

theorem matrix [Nonempty A] [Nonempty B] (g : A → B → ℝ) (p : ∀ x y, 0 ≤ g x y) :
    mean (fun x => mean (g x)) ^ (Fintype.card I ^ 2) ≤
      mean (fun x : I → A => mean (fun y : I → B => ∏ i, ∏ j, g (x i) (y j))) := by
  rw [pow_two,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (mean_nonneg fun x => mean_nonneg (p x)) _)
    (stripe (I := I) g p) (Fintype.card I)).trans
      (stripe (I := I) (fun (y : I → B) x => ∏ j, g x (y j))
        (fun _ _ => prod_nonneg fun _ _ => p _ _))

theorem square (f : A → ℝ) :
    mean f ^ 2 = mean (fun x => mean (fun y => f x * f y)) := by
  simp only [pow_two,mean_left,mean_right]

theorem rectangle [Nonempty A] [Nonempty B] (g : A → B → ℝ) :
    mean (fun x => mean (g x)) ^ 4 ≤
      mean (fun x => mean (fun x' => mean (fun y => mean (fun y' =>
        g x y * g x' y * (g x y' * g x' y'))))) := by
  have h : mean (fun x => mean (g x)) ^ 2 ≤
      mean (fun x => mean (fun x' => mean (fun y => g x y * g x' y))) := by
    rw [mean_comm g]
    refine (mean_sq _).trans_eq ?_
    simp_rw [square]
    exact mean_permute (fun y x x' => g x y * g x' y)
  rw [show 4 = 2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ((mean_sq _).trans (mean_le fun x => ?_))
  exact (mean_sq _).trans_eq (mean_congr fun x' => square _)

end QIso.Energy

