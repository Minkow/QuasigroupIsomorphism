import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit bounds for the calls on a search path (§4)

Logarithms are measured in bits. Each cost inequality below has its hypotheses
in the statement. In particular a bound on a completed interval does not
automatically apply to an abandoned call.
-/
set_option autoImplicit false
open Finset
namespace QIso.Budget
variable {d z v v' g u u' a b t : ℝ}

/-- One unfinished call may be left over after the completed intervals. -/
theorem level_mass {ι : Type*} (S : Finset ι) (w r : ι → ℝ)
    (half : ∀ i ∈ S, w i / 2 ≤ r i) (disjoint_time : ∑ i ∈ S, r i ≤ d)
    (tail : v ≤ d) : (∑ i ∈ S, w i) + v ≤ 3*d := by
  have h := sum_le_sum half
  simp_rw [div_eq_mul_inv] at h
  rw [← sum_mul, ← div_eq_mul_inv] at h
  linarith

theorem level_max (height : ℕ) (w : ℕ → ℝ) (root : w 0 ≤ d)
    (shrink : ∀ j < height, w (j+1) ≤ 3/4 * w j) :
    w height ≤ (3/4 : ℝ)^height * d := by
  induction height with
  | zero => simpa
  | succ j ih =>
    have h := ih fun i hi => shrink i (by omega)
    rw [pow_succ]
    linarith [shrink j (by omega)]

/-- Edges are indexed by their child, so no bound on out-degree is needed. -/
theorem per_level {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (p : κ → ι) (w : ι → ℝ) (r : κ → ℝ) (j : ℕ) (hd : 0 ≤ d)
    (parent : ∀ i ∈ T, p i ∈ S)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hr : ∀ i ∈ T, 0 ≤ r i)
    (upper : ∀ i ∈ S, w i ≤ (3/4 : ℝ)^j * d)
    (mass : ∑ i ∈ S, w i ≤ 3*d) (next : ∑ i ∈ T, r i ≤ 3*d) :
    (∑ i ∈ S, (w i)^2) + (∑ i ∈ T, w (p i) * r i) ≤
      6*d^2 * (3/4 : ℝ)^j := by
  let m := (3/4 : ℝ)^j * d
  have hm : 0 ≤ m := by unfold m; positivity
  calc
    _ ≤ (∑ i ∈ S, m * w i) + (∑ i ∈ T, m * r i) := by
      apply add_le_add
      · apply sum_le_sum
        intro i hi
        rw [sq]
        exact mul_le_mul_of_nonneg_right (upper i hi) (hw i hi)
      · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (upper _ (parent i hi)) (hr _ hi)
    _ = m * ((∑ i ∈ S, w i) + (∑ i ∈ T, r i)) := by rw [mul_add, mul_sum, mul_sum]
    _ ≤ m * (3*d + 3*d) := mul_le_mul_of_nonneg_left (add_le_add mass next) hm
    _ = _ := by unfold m; ring

theorem quadratic_charges (height : ℕ) (cost : ℕ → ℝ)
    (level : ∀ j < height, cost j ≤ 6*d^2 * (3/4 : ℝ)^j) :
    ∑ j ∈ range height, cost j ≤ 24*d^2 := by
  suffices ∑ j ∈ range height, cost j ≤ 24*d^2 * (1-(3/4 : ℝ)^height) by
    nlinarith [show 0 ≤ d^2 * (3/4 : ℝ)^height by positivity]
  induction height with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, pow_succ (3/4 : ℝ) j]
    linarith [ih fun i hi => level i (by omega), level j (by omega)]

theorem replacement_fee (hz : 0 < z) (hv : 0 ≤ v) (drop : u' ≤ u - (t+1)*(8*z)) :
    t*v ≤ (u-u')*v / (8*z) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right drop hv, mul_nonneg hv hz.le]

theorem launch_fee (hz : 0 < z) (hv : 0 ≤ v) (gain : (t+1)*(8*z) ≤ v') :
    t*v ≤ v*v' / (8*z) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left gain hv, mul_nonneg hv hz.le]

theorem rapid_growth (hd : 0 ≤ d) (hz : 0 < z) (hv : v ≤ d)
    (ht : 0 ≤ t) (gain : z*(t+1) ≤ g) : t*v ≤ g*d/z := by
  rw [le_div_iff₀ hz]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv ht) hz.le,
    mul_le_mul_of_nonneg_right gain hd, mul_nonneg hd hz.le]

theorem joint_steps {k : ℝ} (hd : 0 < d) (hz : 0 < z)
    (mass : k*(d/(2*z)) ≤ d) : k ≤ 2*z := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at mass
  apply le_of_mul_le_mul_right _ hd
  linarith

/-- The factor 2d is included, even for a final unsuccessful attempt. -/
theorem two_batches (hz : 1 ≤ z) (hd : z^7 ≤ d) (ha : 0 ≤ a)
    (gain : z^6 ≤ g) : a*d*z^3 + 2*d + g*z^6 ≤ (a+3)*g*d/z := by
  have hz0 : 0 < z := by linarith
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have hg0 : 0 ≤ g := le_trans (by positivity) gain
  have h4 : z^4 ≤ g := (pow_le_pow_right₀ hz (by decide : 4 ≤ 6)).trans gain
  have h1 : z ≤ g := (le_self_pow₀ hz (by decide : 6 ≠ 0)).trans gain
  rw [le_div_iff₀ hz0]
  linarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg ha hd0),
    mul_le_mul_of_nonneg_left h1 hd0, mul_le_mul_of_nonneg_left hd hg0]

/-- Combine the initial guess, ordinary gains, joint extensions and the
quadratic charge. The constant a is shared by the two large-step overheads. -/
theorem branch_bound (hz : 1 ≤ z) (hd : z^7 ≤ d) (ha : 0 ≤ a)
    (bill : b ≤ d + (a+3)*d^2/z + 2*z*(a*d*z^3) + 24*d^2/(8*z)) :
    b ≤ (3*a+7)*d^2/z := by
  have hz0 : 0 < z := by linarith
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have h5 : z^5 ≤ d := (pow_le_pow_right₀ hz (by decide : 5 ≤ 7)).trans hd
  have h1 : z ≤ d := (le_self_pow₀ hz (by decide : 7 ≠ 0)).trans hd
  apply le_trans bill
  field_simp
  linarith [mul_le_mul_of_nonneg_left h1 hd0,
    mul_le_mul_of_nonneg_left h5 (mul_nonneg ha hd0)]

end QIso.Budget

namespace QIso.Budget
variable {d ε z b a : ℝ}

/-- Floors cause at most a factor two in the final exponent. -/
theorem window (hd : 1 ≤ d) (he : 0 ≤ ε) (he' : ε ≤ 1/7)
    (hz : z = (⌊d^ε⌋₊ : ℝ)) :
    1 ≤ z ∧ z ≤ d^ε ∧ d^ε ≤ 2*z ∧ z^7 ≤ d := by
  subst z
  have hp := Real.one_le_rpow hd he
  have h1 : 1 ≤ (⌊d^ε⌋₊ : ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff (d^ε)).mpr hp
  have h2 := Nat.floor_le (show 0 ≤ d^ε by linarith)
  refine ⟨h1, h2, by linarith [Nat.lt_floor_add_one (d^ε)], ?_⟩
  calc
    _ ≤ (d^ε)^7 := pow_le_pow_left₀ (by positivity) h2 _
    _ = d^(ε*(7 : ℕ)) := (Real.rpow_mul_natCast (by linarith) ε 7).symm
    _ ≤ d^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd (by norm_num; linarith)
    _ = d := Real.rpow_one _

/-- The logarithmic branch cost with a completely explicit constant. -/
theorem exponent (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/7)
    (hz : z = (⌊d^ε⌋₊ : ℝ)) (ha : 0 ≤ a)
    (bill : b ≤ d + (a+3)*d^2/z + 2*z*(a*d*z^3) + 24*d^2/(8*z)) :
    b ≤ 2*(3*a+7)*d^((2 : ℝ)-ε) := by
  obtain ⟨h1, _, h2, h7⟩ := window hd he.le he' hz
  have hd0 : 0 < d := by linarith
  have hz0 : 0 < z := by linarith
  apply (branch_bound h1 h7 ha bill).trans
  rw [Real.rpow_sub hd0, Real.rpow_two, ← mul_div_assoc,
    div_le_div_iff₀ hz0 (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (3*a+7)*d^2 by positivity)]

/-- Compute z without an oracle for real logarithms. -/
theorem integer_window (d : ℝ) (h j : ℕ) (hd : 0 ≤ d) (hh : 0 < h) :
    j ≤ ⌊d^((h : ℝ)⁻¹)⌋₊ ↔ j^h ≤ ⌊d⌋₊ := by
  rw [Nat.le_floor_iff (by positivity), Nat.le_floor_iff hd, Nat.cast_pow]
  have hs : (d^((h : ℝ)⁻¹))^h = d := by
    rw [← Real.rpow_mul_natCast hd, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  constructor
  · intro hj
    exact (pow_le_pow_left₀ (by positivity) hj h).trans_eq hs
  · intro hj
    by_contra! h'
    have hr := pow_lt_pow_left₀ h' (by positivity) hh.ne'
    exact (not_lt_of_ge hj) (hs.symm.trans_lt hr)

end QIso.Budget
