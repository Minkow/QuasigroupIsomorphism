import Quasigroup.RestrictionRecurse

/-! Count chart occurrences, phase registers and all dictionary entries of the fully expanded tree. A count does not assign unit bit cost to a chart or a phase. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Restriction
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration GraphCover
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {J : Type w} {Z : Type v}

def footprint (d : ℕ) := ⌊(d:ℝ)^(0.00005:ℝ)⌋₊

def Storage (d : ℕ) :=
  ∀ T : ℕ, (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) → 6*T*budget d ≤ footprint d

theorem storage : ∀ᶠ d : ℕ in atTop, Storage d := by
  filter_upwards [eventually_ge_atTop 1,
    Cluster.Paper.limit (by norm_num : (0.000041:ℝ) < 0.00005) 12] with d h a
  intro T b
  have z : 1 ≤ (d:ℝ) := by exact_mod_cast h
  have p : 0 < (d:ℝ) := by linarith
  have f : (budget d:ℝ) ≤ 2*(d:ℝ)^(0.00004:ℝ) := by
    unfold budget
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (d:ℝ)^(0.00004:ℝ) by positivity),
      Real.one_le_rpow z (by norm_num : (0:ℝ) ≤ 0.00004)]
  apply Nat.le_floor
  push_cast
  have w := mul_le_mul b f (Nat.cast_nonneg _) (by positivity)
  rw [← mul_assoc, mul_comm _ (2:ℝ), mul_assoc,← Real.rpow_add p] at w
  norm_num at a w
  linarith

theorem count (h : Window T d) (b : n ≤ 2^T) (l : r ≤ T) :
    (1+fan T+(budget d+1)+n^(budget d+1))*(fan T+1)^r ≤ 2^(6*T*budget d) := by
  let k := T*(budget d+1)
  have y := h.types
  have z := (prefix_estimate y).1.trans h.names
  have v : 17*T^6 ≤ T*budget d := by
    rw [show 17*T^6=T*(17*T^5) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have a : budget d+1 ≤ k := Nat.le_mul_of_pos_left _ (by omega)
  have o : 1+fan T ≤ 2^k := by
    rw [add_comm]
    exact (width T).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have m : budget d+1 ≤ 2^k := a.trans Nat.lt_two_pow_self.le
  have i : n^(budget d+1) ≤ 2^k := by rw [show k = T*(budget d+1) from rfl,pow_mul]; exact Nat.pow_le_pow_left b _
  have f : 1+fan T+(budget d+1)+n^(budget d+1) ≤ 2^(k+2) := by
    rw [pow_add 2 k]
    omega
  refine (Nat.mul_le_mul f (nodes l)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have u : T ≤ T*budget d := Nat.le_mul_of_pos_right _ (by have := (powers h).1; omega)
  unfold k
  rw [mul_add,mul_one,mul_assoc 6]
  omega

end QIso.Restriction

