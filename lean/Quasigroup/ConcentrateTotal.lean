import Quasigroup.ConcentrateSearch
import Quasigroup.MiddleReserve

/-! Account for the adaptive trials over all prefixes and all points at once, including the probes of incorrect names. Leave an explicit margin in the target exponent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
open Middle
variable {p W g d k a l m : ℕ} {η ζ : ℝ} (h : Conditions W g d η)

def searchCap (W d k a : ℕ) := a*(5*d+1)*2^(d*probeCap W k)

include h in
theorem probes_small (small : k ≤ level W g 11) (room : l ≤ g) :
    l+6+probeCap W k ≤ level W g 14 := by
  have b := h.capacity (by decide : 12 < 13) (by decide : 262144 ≤ 1048576)
  have c : penalty W k ≤ 65536*level W g 12 := by
    rw [penalty,mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ small).trans_eq (times _ _ _))
  have y := h.capacity (by decide : 13 < 14) (by decide : 10 ≤ 1048576)
  have z := h.Wle.trans (h.monotone (by decide : 1 ≤ 13))
  have t := h.up 13
  have j := h.pos 13
  unfold probeCap
  omega

include h in
theorem free (b : 1 ≤ ζ*W) :
    (↑(d*level W g 14:ℕ):ℝ) ≤ ζ*d^2/16 := by
  have z : 16*(level W g 14:ℝ) ≤ (level W g 15:ℝ) := by
    exact_mod_cast h.capacity (by decide : 14 < 15) (by decide : 16 ≤ 1048576)
  have w := (Conditions.mk h.toWidth h.budget b).room
  rw [Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left (z.trans w) (Nat.cast_nonneg (α := ℝ) d)]

include h in
theorem all_trials (small : k ≤ level W g 11) (room : l ≤ g)
    (b : 1 ≤ ζ*W) (names : a ≤ 2^(d*(l+1))) :
    a ≤ searchCap W d k a ∧ (searchCap W d k a:ℝ) ≤ 2^(ζ*d^2/16) := by
  refine ⟨(Nat.le_mul_of_pos_right a (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
  have r : searchCap W d k a ≤ 2^(d*level W g 14) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul names (show 5*d+1 ≤ 2^(5*d) from Nat.lt_two_pow_self))).trans ?_
    rw [← pow_add,← pow_add,show d*(l+1)+5*d+d*probeCap W k =
      d*(l+6+probeCap W k) by ring]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (probes_small h small room))
  refine (Nat.cast_le.mpr r).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (free h b)

end QIso.Concentration

