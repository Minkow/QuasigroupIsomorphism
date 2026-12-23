import Quasigroup.ThinningFinish

/-! Two shifts per bit of d always suffice. The ceiling of the binary logarithm is taken on integers, uniformly in the other parameters. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Thinning
open Forecast Filter
variable {T W l d : ℕ} {η : ℝ}

def fuel (d : ℕ) := 2*Nat.clog 2 d

def priceCap (d : ℕ) := ⌊(d:ℝ)^(0.05:ℝ)⌋₊

theorem sufficient (d : ℕ) : (d:ℝ) ≤ (3/2:ℝ)^fuel d := by
  have u : (d:ℝ) ≤ (2:ℝ)^Nat.clog 2 d := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) d
  rw [fuel,pow_mul]
  exact u.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

structure Room (d : ℕ) : Prop where
  names : limitArity d + fuel d ≤ priceCap d
  card : (priceCap d+1)*(allowance d)^10 ≤ d
  gap : 10*(allowance d)^2 ≤ d

theorem room : ∀ᶠ d : ℕ in atTop, Room d := by
  filter_upwards [Forecast.bits,eventually_ge_atTop 1,
    Cluster.Paper.limit (by norm_num : (0.02:ℝ) < 0.05) 3,
    Cluster.Paper.limit (by norm_num : (0.05001:ℝ) < 1) 2,
    Cluster.Paper.limit (by norm_num : (0.000002:ℝ) < 1) 10] with d f n a b c
  have v : 1 ≤ (d:ℝ) := by exact_mod_cast n
  have z : (allowance d:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) := Nat.floor_le (by positivity)
  have w : (priceCap d:ℝ) ≤ (d:ℝ)^(0.05:ℝ) := Nat.floor_le (by positivity)
  have t : Nat.clog 2 d ≤ allowance d := (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((Nat.le_add_right d _).trans f)
  refine ⟨?_,?_,?_⟩
  · have y := z.trans (Real.rpow_le_rpow_of_exponent_le v
      (by norm_num : (0.000001:ℝ) ≤ 0.02))
    have u : (limitArity d:ℝ) ≤ (d:ℝ)^(0.02:ℝ) := Nat.floor_le (by positivity)
    apply Nat.le_floor
    unfold fuel
    push_cast
    linarith [show (Nat.clog 2 d:ℝ) ≤ (allowance d:ℝ) by exact_mod_cast t]
  · have y : (priceCap d:ℝ)+1 ≤ 2*(d:ℝ)^(0.05:ℝ) := by
      linarith [Real.one_le_rpow v (by norm_num : (0:ℝ) ≤ 0.05)]
    rw [Real.rpow_one,show (0.05001:ℝ)=0.05+0.000001*(10:ℕ) by norm_num,
      Real.rpow_add (by positivity),← mul_assoc,
      Real.rpow_mul_natCast (by positivity)] at b
    exact_mod_cast (mul_le_mul y (pow_le_pow_left₀ (by positivity) z 10)
      (by positivity) (by positivity)).trans b.le
  rw [Real.rpow_one,show (0.000002:ℝ)=0.000001*(2:ℕ) by norm_num,
    Real.rpow_mul_natCast (by positivity)] at c
  exact_mod_cast (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z 2)
    (by norm_num : (0:ℝ) ≤ 10)).trans c.le

theorem Room.margin (r : Room d) (inv : 1 ≤ η*W) (k : W ≤ allowance d) (w : 0 < W) :
    10*(W:ℝ) ≤ η*d := by
  have u := (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left k 2)).trans r.gap
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr w)
  nlinarith [show 10*(W:ℝ)^2 ≤ d by exact_mod_cast u,
    mul_le_mul_of_nonneg_left inv (Nat.cast_nonneg (α := ℝ) d)]

end QIso.Thinning

