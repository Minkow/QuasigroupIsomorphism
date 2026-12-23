import Quasigroup.Phase

/-! Cross terms in the spectrum of a residual. The two frequency shifts have
opposite signs, and the second identity includes the translation phase. -/
namespace QIso.Fourier
open Finset
open scoped ComplexConjugate
noncomputable section
variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

def cross (f g : G → ℂ) (h : G) (ξ : Dual G) : ℂ :=
  hat (fun x => f (x+h) * conj (g x)) ξ

theorem Phase.left_cross (p : Phase G) (f : G → ℂ) (h : G) (ξ : Dual G) :
    cross p.q f h ξ = p.q h * conj (hat (p.remove f) (p.B h - ξ)) := by
  rw [cross, hat, hat, ← mean_conj, ← mean_left]
  refine mean_congr fun x => ?_
  simp only [p.polar, remove, sub_char, map_mul, starRingEnd_self_apply]
  ring

theorem Phase.right_cross (p : Phase G) (f : G → ℂ) (h : G) (ξ : Dual G) :
    cross f p.q h ξ = p.q h * (ξ - p.B h) h * hat (p.remove f) (ξ - p.B h) := by
  rw [cross, hat, hat, ← mean_left]
  refine mean_equiv (Equiv.addRight h) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, remove, p.polar, AddChar.map_add_eq_mul, map_mul]
  have hz := cancel_unit ((ξ - p.B h).norm_apply h)
  generalize he : (ξ - p.B h) h = e at *
  rw [sub_char, map_mul, starRingEnd_self_apply]
  have hu := cancel_unit (p.unit h)
  have hb := cancel_unit ((p.B h).norm_apply x)
  symm
  let w := f (x+h) * conj (p.q x) * conj (ξ x)
  calc
    _ = w * (e * conj e) * (p.q h * conj (p.q h)) * (p.B h x * conj (p.B h x)) := by
      unfold w
      ring
    _ = _ := by rw [hz, hu, hb, mul_one, mul_one, mul_one]

theorem cross_expand (f g : G → ℂ) (h : G) (ξ : Dual G) :
    hat (diff (f-g) h) ξ =
      hat (diff f h) ξ - cross g f h ξ - cross (f-g) g h ξ := by
  unfold cross hat
  rw [← mean_sub, ← mean_sub]
  refine mean_congr fun x => ?_
  simp only [diff, Pi.sub_apply, map_sub]
  ring

def predict (q : I → Phase G) (c : I → ℂ) (x : G) := ∑ i, c i * (q i).q x

theorem predict_left (q : I → Phase G) (c : I → ℂ) (f : G → ℂ) (h : G) (ξ : Dual G) :
    cross (predict q c) f h ξ = ∑ i, c i * cross (q i).q f h ξ := by
  simp only [cross, hat, predict, sum_mul, mean_sum]
  exact sum_congr rfl fun i _ => by
    rw [← mean_left]
    exact mean_congr fun x => by ring

theorem predict_right (q : I → Phase G) (c : I → ℂ) (f : G → ℂ) (h : G) (ξ : Dual G) :
    cross f (predict q c) h ξ = ∑ i, conj (c i) * cross f (q i).q h ξ := by
  simp only [cross, hat, predict, map_sum, map_mul, mul_sum, sum_mul, mean_sum]
  exact sum_congr rfl fun i _ => by
    rw [← mean_left]
    exact mean_congr fun x => by ring

theorem sum_cap {r : ℝ} {f : I → ℂ} (h : ∀ i, ‖f i‖ ≤ r) : ‖∑ i, f i‖ ≤ Fintype.card I * r := by
  apply (norm_sum_le _ _).trans
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (g := fun _ => r) (fun i _ => h i)

/-- A pointwise off-graph bound. Each hypothesis is an inequality at
one explicitly named frequency. No averaging over exceptional directions. -/
theorem off_graph {q : I → Phase G} {c : I → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (f : G → ℂ) (h : G) (ξ : Dual G) (ρ : ℝ)
    (hs : ‖hat (diff f h) ξ‖ ≤ ρ)
    (hl : ∀ i, ‖hat ((q i).remove f) ((q i).B h - ξ)‖ ≤ ρ)
    (hr : ∀ i, ‖hat ((q i).remove (f - predict q c)) (ξ - (q i).B h)‖ ≤ 2*ρ) :
    ‖hat (diff (f - predict q c) h) ξ‖ ≤ (1 + 3 * Fintype.card I) * ρ := by
  have l : ‖cross (predict q c) f h ξ‖ ≤ Fintype.card I * ρ := by
    rw [predict_left]
    refine sum_cap fun i => ?_
    rw [norm_mul, Phase.left_cross, norm_mul, Complex.norm_conj, Phase.unit, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (hl i)
  have r : ‖cross (f - predict q c) (predict q c) h ξ‖ ≤ Fintype.card I * (2*ρ) := by
    rw [predict_right]
    refine sum_cap fun i => ?_
    rw [norm_mul, Complex.norm_conj, Phase.right_cross, norm_mul, norm_mul,
      Phase.unit, AddChar.norm_apply, one_mul, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (hr i)
  rw [cross_expand]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hs l)) r).trans ?_)
  exact le_of_eq (by ring)

end
end QIso.Fourier
