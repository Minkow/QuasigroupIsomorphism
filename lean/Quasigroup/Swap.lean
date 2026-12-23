import Quasigroup.Bilinear

/-! The non-symmetric graph estimate. The change of variables is made
before averaging. No maximizing shift, inverse theorem or choice of phase occurs. -/
namespace QIso.Fourier
open scoped ComplexConjugate
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

def crossed (F : G → G → ℂ) (a : G) : ℂ :=
  mean fun x => mean fun y => F x y * conj (F (y+a) (x-a))

theorem on_diagonal (F : G → G → ℂ) (u : G → ℂ) :
    mean (fun x => mean (fun y => u (x+y) * F x y)) =
      mean (fun s => u s * mean (fun x => F x (s-x))) := by
  simp only [← mean_left]
  rw [mean_comm (fun s x => u s * F x (s-x))]
  exact mean_congr fun x => mean_equiv (Equiv.addLeft x) _ _ fun y => by simp

theorem square_on_diagonal (F : G → G → ℂ) :
    Complex.ofReal (mean fun s => ‖mean (fun x => F x (s-x))‖ ^ 2) =
      mean (crossed F) := by
  rw [coe_mean]
  simp only [mean_square]
  rw [mean_comm (fun s x => mean fun t => F x (s-x) * conj (F t (s-t)))]
  unfold crossed
  rw [mean_permute (fun a x y => F x y * conj (F (y+a) (x-a)))]
  refine mean_congr fun x => ?_
  symm
  refine mean_equiv (Equiv.addRight x) _ _ fun y => ?_
  refine mean_equiv (Equiv.addLeft y) _ _ fun a => ?_
  simp only [Equiv.coe_addRight, Equiv.coe_addLeft, add_sub_cancel_right]
  rw [show y+x-(y+a) = x-a by abel]

/-- One Cauchy--Schwarz step on the conditional average and another on the shifts. -/
theorem swapped (F : G → G → ℂ) {u : G → ℂ} (hu : Small u) {R : ℝ}
    (h : ∀ a, ‖crossed F a‖ ^ 2 ≤ R) :
    ‖mean (fun x => mean (fun y => u (x+y) * F x y))‖ ^ 4 ≤ R := by
  rw [on_diagonal, show (4:ℕ) = 2*2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (mean_CS_mul hu _) 2).trans ?_
  have hn : 0 ≤ mean fun s => ‖mean (fun x => F x (s-x))‖ ^ 2 :=
    mean_nonneg fun _ => sq_nonneg _
  rw [← coe_norm hn, square_on_diagonal]
  exact (mean_CS _).trans (mean_bound h)

theorem phase_identity (B : Form G) (x y a : G) :
    conj (B x y) * B (y+a) (x-a) =
      (B - transpose B) y x * B a x * conj (B y a * B a a) := by
  rw [skew_apply, map_add, AddChar.add_apply, char_sub, char_sub, map_mul]
  ring

def weight (B : Form G) (U u : G → ℂ) (x y : G) : ℂ :=
  U x * conj (u y) * conj (B x y)

theorem crossed_bound (B : Form G) {U u : G → ℂ} (hU : Small U) (hu : Small u) (a : G) :
    ‖crossed (weight B U u) a‖ ^ 2 ≤ density (fun y => (B - transpose B) y = 0) := by
  let V (x : G) := U x * u (x-a) * B a x
  let W (y : G) := conj (u y * U (y+a) * B y a * B a a)
  have hv : Small V := fun x => unit_mul (unit_mul (hU _) (hu _)) (B a |>.norm_apply x).le
  have hw : Small W := by
    intro y
    unfold W
    rw [Complex.norm_conj]
    exact unit_mul (unit_mul (unit_mul (hu _) (hU _)) ((B y).norm_apply a).le)
      ((B a).norm_apply a).le
  have he : crossed (weight B U u) a =
      mean (fun x => mean (fun y => V x * W y * (B - transpose B) y x)) := by
    refine mean_congr fun x => mean_congr fun y => ?_
    unfold weight V W
    simp only [map_mul, starRingEnd_self_apply]
    have hi := phase_identity B x y a
    rw [map_mul] at hi
    linear_combination (U x * conj (u y) * conj (U (y+a)) * u (x-a)) * hi
  rw [he]
  exact bilinear _ hv hw

theorem beta_nonneg (u : G → ℂ) (B : Form G) : 0 ≤ beta u B :=
  mean_nonneg fun _ => sq_nonneg _

/-- This holds for every characteristic and does not require B to be invertible. -/
theorem skew_graph {u : G → ℂ} (hu : Small u) (B : Form G) :
    beta u B ^ 4 ≤ density (fun y => (B - transpose B) y = 0) := by
  let U (x : G) := conj (hat (diff u x) (B x))
  have hU : Small U := by
    intro x
    rw [show U x = _ from rfl, Complex.norm_conj]
    exact (hu.diff_bound _).hat_bound _
  have he : Complex.ofReal (beta u B) =
      mean (fun x => mean (fun y => u (x+y) * weight B U u x y)) := by
    rw [beta, coe_mean]
    refine mean_congr fun x => ?_
    rw [ofNormSq]
    change hat (diff u x) (B x) * U x = _
    rw [hat, ← mean_right]
    refine mean_congr fun y => ?_
    rw [weight, diff, add_comm y x]
    ring
  rw [← coe_norm (beta_nonneg u B), he]
  exact swapped _ hu (crossed_bound B hU hu)

end
end QIso.Fourier
