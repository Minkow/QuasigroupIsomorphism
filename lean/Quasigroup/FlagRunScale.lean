import Quasigroup.FlagRunSearch

/-! Use the ceiling of the small power as a common denominator. A single eventual event in the input size supplies every numerical reserve used below. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Filter
universe u v w z
variable {d n s m : ℕ}

def σ : ℝ := 0.00000001
def size (d : ℕ) := ⌈(d:ℝ)^σ⌉₊

def configure (d n s : ℕ) : Limits where
  d := d
  n := n
  D := 4*s*d
  W := s^2
  T := 34000*s^6
  a := 8400*s^5
  h := 2*s
  η := 1/(s:ℝ)
  ξ := 50*(s:ℝ)^5

structure Room (d s : ℕ) : Prop where
  enough : Restriction.Enough d
  base : 34000 ≤ s
  large : s^10 ≤ d
  exponent : d+2 ≤ 2^s
  types : ((34000*s^6:ℕ):ℝ) ≤ (d:ℝ)^(0.000001:ℝ)

theorem digits : ∀ᶠ d : ℕ in atTop, d+2 ≤ 2^size d := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Budget.bits_dominated (by norm_num [σ] : 0 < σ)),eventually_ge_atTop 2] with d h hd
  have a : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have j := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ) < (d:ℝ)+2) (show (d:ℝ)+2 ≤ 2*(d:ℝ) by linarith)
  rw [Real.logb_mul (by norm_num) (by linarith),Real.logb_self_eq_one (by norm_num)] at j
  have y : Real.logb 2 ((d:ℝ)+2) ≤ (size d:ℝ) := (j.trans h).trans (Nat.le_ceil _)
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast] at y
  exact_mod_cast y

theorem room : ∀ᶠ d : ℕ in atTop, Room d (size d) := by
  filter_upwards [Restriction.enough,digits,eventually_ge_atTop 1,
    Forecast.compare (by norm_num [σ] : (0:ℝ) < σ) le_rfl 34000,
    Forecast.compare (by norm_num [σ] : σ < (0.00000002:ℝ)) (by norm_num [σ]) 1]
      with d h b g a k
  simp only [Real.rpow_zero,Nat.ceil_one,mul_one] at a
  rw [one_mul] at k
  have z : 34000 ≤ size d := a.trans Forecast.slacken
  have u : (size d:ℝ) ≤ (d:ℝ)^(0.00000002:ℝ) :=
    (Nat.cast_le.mpr k).trans (Nat.floor_le (by positivity))
  have w : 1 ≤ (d:ℝ) := by exact_mod_cast g
  refine ⟨h,z,?_,b,?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) u _).trans ?_
    rw [←Real.rpow_mul_natCast (by positivity)]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le w
      (show (0.00000002:ℝ)*(10:ℕ) ≤ (1:ℝ) by norm_num)
  have f : 34000*size d^6 ≤ size d^7 := by
    rw [pow_succ' (size d) 6]
    exact Nat.mul_le_mul_right _ z
  refine (Nat.cast_le.mpr f).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) u _).trans ?_
  rw [←Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le w (by norm_num)

end QIso.FlagRun

