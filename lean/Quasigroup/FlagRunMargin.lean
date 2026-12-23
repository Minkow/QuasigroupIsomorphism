import Quasigroup.FlagRunWidths

/-! After all shear layers the positional logarithm is at most 864 s⁴d. The active dimension margin uses only d ≥ s¹⁰ and the square of s for the field envelope. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Filter
universe u v w z
variable {d n s m : ℕ}
namespace Room
variable (r : Room d s)
include r

theorem reserve : 510*(s:ℝ)^7 ≤ (configure d n s).budget := by
  change 510*(s:ℝ)^7 ≤ 1/(s:ℝ)*d
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (Nat.cast_pos.mpr r.pos)]
  have t : 510*s^7*s ≤ d := by
    have k := r.base
    have l : 510 ≤ s^2 := by nlinarith
    rw [mul_assoc,←pow_succ]
    exact ((Nat.mul_le_mul_right _ l).trans_eq (pow_add s 2 8).symm).trans r.large
  exact_mod_cast t

theorem floor : 4 ≤ (configure d n s).budget := by
  have h : (1:ℝ) ≤ (s:ℝ)^7 := one_le_pow₀ r.real
  linarith [r.reserve (n := n)]

theorem small : ((s^2:ℕ):ℝ) ≤ (configure d n s).budget := by
  rw [Nat.cast_pow]
  have h := pow_le_pow_right₀ r.real (by decide : 2 ≤ 7)
  linarith [r.reserve (n := n),sq_nonneg (s:ℝ)]

theorem large_factor :
    200*(1+(configure d n s).ξ)*(configure d n s).W ≤ 20*(configure d n s).budget := by
  change 200*(1+50*(s:ℝ)^5)*((s^2:ℕ):ℝ) ≤ _
  rw [Nat.cast_pow]
  linarith [pow_le_pow_right₀ r.real (by decide : 2 ≤ 7),r.reserve (n := n)]

theorem height (h : m ≤ s) : d+m*(configure d n s).budget ≤
    (↑(2*s:ℕ):ℝ)*(configure d n s).budget := by
  have u : (s:ℝ)*(configure d n s).budget = d := by
    have t := r.pos
    change (s:ℝ)*(1/(s:ℝ)*d) = d
    field_simp
  push_cast
  have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    ((by norm_num : (0:ℝ) ≤ 4).trans (r.floor (n := n)))
  linarith

theorem terminal : (configure d n s).cap ≤ 864*s^4*d := by
  have h : 2*(2*s+1) ≤ 6*s := by have := r.pos; omega
  exact (Nat.mul_le_mul_left (4*s*d) (Nat.pow_le_pow_left h 3)).trans_eq (by ring)

theorem support : ((configure d n s).cap:ℝ) ≤
    (configure d n s).ξ*(20*(configure d n s).budget) := by
  refine (Nat.cast_le.mpr (r.terminal (n := n))).trans ?_
  change ((864*s^4*d:ℕ):ℝ) ≤ 50*(s:ℝ)^5*(20*(1/(s:ℝ)*d))
  push_cast
  have t := r.pos
  field_simp
  nlinarith

end Room

end QIso.FlagRun

