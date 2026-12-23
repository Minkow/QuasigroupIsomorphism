import Quasigroup.Mixed

/-! From a list of retained quadratic phases to bounds on all its shifts.
The conditional-mean hypothesis needs only orthogonality to the retained phases. -/
namespace QIso.Fourier
open Finset
open scoped ComplexConjugate
noncomputable section
variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

namespace Phase

omit [Fintype G] in
theorem at_zero (p : Phase G) : p.q 0 = 1 := by
  have he := p.polar 0 0
  rw [map_zero p.B, AddChar.zero_apply, mul_one, zero_add] at he
  have hn : p.q 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [p.unit]; exact one_ne_zero)
  exact mul_left_cancel₀ hn ((he.symm).trans (mul_one _).symm)

omit [Fintype G] in
def linear (p : Phase G) (hz : p.B = 0) : Dual G where
  toFun := p.q
  map_zero_eq_one' := p.at_zero
  map_add_eq_mul' x y := by rw [p.polar, hz]; simp

theorem same_polar (p t : Phase G) (he : p.B = t.B) (hn : p.q ≠ t.q) :
    mean (p.divide t).q = 0 := by
  let χ := (p.divide t).linear (show p.B - t.B = 0 by rw [he, sub_self])
  have hχ : χ ≠ 0 := by
    intro hz
    apply hn
    funext x
    have hx : p.q x * conj (t.q x) = 1 := congrArg (fun u : Dual G => u x) hz
    linear_combination t.q x * hx - p.q x * cancel_unit (t.unit x)
  change mean (fun x => χ x) = _
  rw [orth, if_neg hχ]

theorem shift_hat (p : Phase G) (u : G → ℂ) (χ : Dual G) :
    hat (p.remove u) χ = mean ((p.shift χ).remove u) :=
  mean_congr fun x => by simp only [remove, shift, map_mul]; ring

omit [Fintype I] in
theorem shift_outside {q : I → Phase G}
    (hi : Function.Injective fun i => (q i).B) (i : I) {χ : Dual G} (hχ : χ ≠ 0) :
    ∀ j, (q j).q ≠ ((q i).shift χ).q := by
  intro j he
  have heq : (q j).B = (q i).B := by
    ext h x
    have h1 := (q j).polar h x
    rw [he] at h1
    have h2 := ((q i).shift χ).polar h x
    have nz (t : G) : ((q i).shift χ).q t ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
    exact mul_left_cancel₀ (mul_ne_zero (nz x) (nz h)) (h1.symm.trans h2)
  have hh : j = i := hi heq
  subst j
  apply hχ
  ext x
  have hm : (q i).q x = (q i).q x * χ x := congrFun he x
  have nz : (q i).q x ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  exact mul_left_cancel₀ nz (hm.symm.trans (mul_one _).symm)

theorem expansion (t : Phase G) (q : I → Phase G) (c : I → ℂ) :
    mean (t.remove (predict q c)) = ∑ i, c i * mean ((q i).divide t).q := by
  unfold remove predict
  simp only [sum_mul, mean_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mean_left]
  exact mean_congr fun x => by rw [mul_assoc]; rfl

theorem outside (t : Phase G) {q : I → Phase G} {c : I → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hout : ∀ i, (q i).q ≠ t.q)
    (hsep : ∀ i, (q i).B ≠ t.B → density (fun h => ((q i).B - t.B) h = 0) ≤ r^2) :
    ‖mean (t.remove (predict q c))‖ ≤ Fintype.card I * r := by
  rw [expansion]
  refine sum_cap fun i => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans ?_
  by_cases hi : (q i).B = t.B
  · rw [same_polar _ _ hi (hout i), norm_zero]; exact hr
  · exact le_of_sq_le_sq (by exact (polar_bound _).trans (hsep i hi)) hr

theorem residual (t : Phase G) {q : I → Phase G} {c : I → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : Fintype.card I * r ≤ ρ) (f : G → ℂ)
    (hproj : ∀ i, mean ((q i).remove (f - predict q c)) = 0)
    (hcut : (∀ i, (q i).q ≠ t.q) → ‖mean (t.remove f)‖ ≤ ρ)
    (hsep : ∀ i, (q i).B ≠ t.B → density (fun h => ((q i).B - t.B) h = 0) ≤ r^2) :
    ‖mean (t.remove (f - predict q c))‖ ≤ 2*ρ := by
  by_cases ho : ∀ i, (q i).q ≠ t.q
  · have hw := (t.outside hc hr ho hsep).trans hρ
    have he : mean (t.remove (f - predict q c)) =
        mean (t.remove f) - mean (t.remove (predict q c)) := by
      rw [← mean_sub]
      exact mean_congr fun x => by rw [remove, Pi.sub_apply, sub_mul]; rfl
    rw [he, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hcut ho) hw)
  · push_neg at ho
    obtain ⟨i, hi⟩ := ho
    have hzero : t.remove (f - predict q c) = (q i).remove (f - predict q c) := by
      funext x
      rw [remove, remove, hi]
    rw [hzero, hproj i, norm_zero]
    have : 0 ≤ ρ := le_trans (by positivity) hρ
    positivity

end Phase
end
end QIso.Fourier
