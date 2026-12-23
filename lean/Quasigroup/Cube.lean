import Quasigroup.Graphs

/-! A direct finite proof of the three-variable estimate. All shifts are
uniform, including zero. This version allows complex test functions. -/
namespace QIso.Fourier
open Finset
open scoped ComplexConjugate
noncomputable section
variable {G A D : Type*} [AddCommGroup G] [Fintype G] [Fintype A] [Fintype D]

theorem mean_prod {K : Type*} [Field K] (f : A × D → K) :
    mean f = mean (fun a => mean (fun b => f (a,b))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  rw [div_div, mul_comm (Fintype.card D : K)]

theorem mean_CS_four [Nonempty A] (f : A → ℂ) :
    ‖mean f‖ ^ 4 ≤ mean fun a => ‖f a‖ ^ 4 := by
  simp only [show (4:ℕ) = 2*2 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (mean_CS f) 2).trans (mean_sq _)

theorem mean_double [Nonempty A] [Nonempty D] (f : A → D → ℂ) (k : ℕ)
    (hk : k = 2 ∨ k = 4) :
    ‖mean (fun a => mean (f a))‖ ^ k ≤ mean (fun a => mean (fun b => ‖f a b‖ ^ k)) := by
  rcases hk with rfl | rfl
  · exact (mean_CS _).trans (mean_le fun _ => mean_CS _)
  · exact (mean_CS_four _).trans (mean_le fun _ => mean_CS_four _)

/-- Square on the variable which the exposed weight omits.
The outer variable may itself consist of many other variables. -/
theorem expose [Nonempty A] (w : A → ℂ) (hw : ∀ a, ‖w a‖ ≤ 1) (F : A → G → ℂ)
    (k : ℕ) (hk : k = 2 ∨ k = 4) :
    ‖mean (fun a => w a * mean (F a))‖ ^ (2*k) ≤
    mean (fun h => mean (fun x => ‖mean (fun a => diff (F a) h x)‖ ^ k)) := by
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (mean_CS_mul hw _) k).trans ?_
  have hn : 0 ≤ mean fun a => ‖mean (F a)‖ ^ 2 := mean_nonneg fun _ => sq_nonneg _
  have he : Complex.ofReal (mean (fun a => ‖mean (F a)‖ ^ 2)) =
      mean (fun h => mean (fun x => mean (fun a => diff (F a) h x))) := by
    rw [coe_mean, ← mean_permute (fun a h x => diff (F a) h x)]
    exact mean_congr fun a => (Phase.mean_corr (F a)).symm
  rw [← coe_norm hn, he]
  exact mean_double _ _ hk

theorem box_two (v : G → ℂ) (x : G) {B C : G → ℂ} (hB : Small B) (hC : Small C) :
    ‖mean (fun y => mean (fun z => B z * C y * v (x+y+z)))‖ ^ 4 ≤ fourth v := by
  rw [mean_comm (fun y z => B z * C y * v (x+y+z))]
  simp only [mul_assoc, mean_left]
  refine (expose B hB (fun z y => C y * v (x+y+z)) 2 (.inl rfl)).trans ?_
  rw [fourth_eq]
  refine mean_le fun h => mean_bound fun y => ?_
  have he : mean (fun z => diff (fun t => C t * v (x+t+z)) h y) =
      diff C h y * corr v h := by
    rw [corr, ← mean_left]
    refine mean_equiv (Equiv.addLeft (x+y)) _ _ fun z => ?_
    simp only [diff, map_mul, Equiv.coe_addLeft]
    rw [show x + (y+h) + z = x+y+z+h by abel]
    ring
  rw [he, norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (hC.diff_bound h y)) 2

def tri (u : G → ℂ) (A B C : G → G → ℂ) : ℂ :=
  mean fun x => mean fun y => mean fun z => u (x+y+z) * A y z * B x z * C x y

theorem box_three (u : G → ℂ) {A B C : G → G → ℂ}
    (hA : ∀ y, Small (A y)) (hB : ∀ x, Small (B x)) (hC : ∀ x, Small (C x)) :
    ‖tri u A B C‖ ^ 8 ≤ cube u := by
  let W (a : G × G) := A a.1 a.2
  let F (a : G × G) (x : G) := B x a.2 * C x a.1 * u (x+a.1+a.2)
  have he : tri u A B C = mean (fun a => W a * mean (F a)) := by
    rw [tri, mean_prod, mean_permute (fun x y z => u (x+y+z) * A y z * B x z * C x y)]
    refine mean_congr fun y => mean_congr fun z => ?_
    rw [← mean_left]
    exact mean_congr fun x => by simp only [W, F]; ring
  rw [he]
  refine (expose W (fun a => hA _ _) F 4 (.inr rfl)).trans ?_
  refine mean_le fun h => mean_bound fun x => ?_
  let V (z : G) := B (x+h) z * conj (B x z)
  let T (y : G) := C (x+h) y * conj (C x y)
  have hv : Small V := fun z => unit_mul (hB _ _) (by rw [Complex.norm_conj]; exact hB _ _)
  have ht : Small T := fun y => unit_mul (hC _ _) (by rw [Complex.norm_conj]; exact hC _ _)
  have hm : mean (fun a => diff (F a) h x) =
      mean (fun y => mean (fun z => V z * T y * diff u h (x+y+z))) := by
    rw [mean_prod]
    refine mean_congr fun y => mean_congr fun z => ?_
    simp only [diff, F, V, T, map_mul]
    rw [show x+h+y+z = x+y+z+h by abel]
    ring
  rw [hm]
  exact box_two _ x hv ht

end
end QIso.Fourier
