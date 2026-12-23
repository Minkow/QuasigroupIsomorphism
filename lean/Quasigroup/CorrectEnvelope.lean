import Quasigroup.CorrectDigits
import Quasigroup.PanelWindow

/-! An eventual comparison bound uniform in table shape, modulus and alphabet. Positions of equal type are all counted. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]

open Filter Forecast

open Plot Palette Panel

def Cost (c d : ℕ) := ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
  ∀ b : ℕ, b ≤ 2^digits T d (slots d) (rows T (slots d)) →
    (b:ℝ)^c ≤ 2^((d:ℝ)^(1.02:ℝ))

theorem cost (c : ℕ) : ∀ᶠ d : ℕ in atTop, Cost c d := by
  filter_upwards [digit_estimate,
    Cluster.Paper.limit (by norm_num : (1.002:ℝ) < 1.02) (7*c)] with d v h
  intro T y u b x
  have a := Nat.cast_le (α := ℝ) |>.mpr (Nat.pow_le_pow_left x c)
  rw [← pow_mul] at a
  push_cast at a
  apply a.trans
  rw [← Real.rpow_natCast,Nat.cast_mul]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [mul_le_mul_of_nonneg_right (v T y u) (Nat.cast_nonneg (α := ℝ) c)]

variable {s : Shape.{u}} {Z : Type v} [DecidableEq Z] {c : ℕ}

theorem cells (len : s.length ≤ T) (small : ∀ i : Focus s, Fintype.card i.axis.V ≤ 2^d) :
    Fintype.card (Cell s) ≤ 2^(T*d) := by
  rw [Fintype.card_congr (Panel.product s).toEquiv,Fintype.card_pi]
  refine (prod_le_prod' (fun i _ => small i)).trans ?_
  rw [prod_const,card_univ,Panel.width,← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ len)

theorem total (F : Cell s → Z) (len : s.length ≤ T)
    (small : ∀ i : Focus s, Fintype.card i.axis.V ≤ 2^d)
    (h : Cost c d) (y : 1 ≤ T) (u : (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ)) (base : n ≤ 2^T) :
    (comparisons n (rows T (slots d)) (slots d) F:ℝ)^c ≤ 2^((d:ℝ)^(1.02:ℝ)) :=
  h T y u _ (comparisons_le F (cells len small) base)

end QIso.Correct

