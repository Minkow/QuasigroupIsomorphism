import Quasigroup.PrimeCutsScale
import Quasigroup.PrimeCutsGrowing

/-! A sufficient condition uniform in all five parameters. The only eventual hypothesis independent of them is the pre-existing flag room condition for dimensions above the original dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {d z L A H c t W : ℕ}
set_option maxHeartbeats 460000

theorem reserve (base : 43 ≤ t) (ll : L ≤ t) (aa : A ≤ t) (zz : z ≤ t) (ww : W ≤ t)
    (lp : 0 < L) (ap : 0 < A) (zp : 0 < z)
    (cc : c ≤ t) (cheap : costLog d ≤ t) (dp : 0 < d)
    (power : (t:ℝ)^68 ≤ (d:ℝ)^FlagRun.σ)
    (flag : FlagRun.Room (L*d) (FlagRun.size (L*d))) :
    Parameters c d z L A ∧ Space d z L A W := by
  have gt : 0 < t := by omega
  have w : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have s : t^68 ≤ d := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact (power.trans (Real.rpow_le_rpow_of_exponent_le w
      (show FlagRun.σ ≤ 1 by norm_num [FlagRun.σ]))).trans_eq (Real.rpow_one _)
  have b : t^5 ≤ d := (Nat.pow_le_pow_right gt (by decide : 5 ≤ 68)).trans s
  have j : A ≤ d := aa.trans ((Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) _).trans b)
  have m : (t:ℝ)^68 ≤ ((L*d:ℕ):ℝ)^FlagRun.σ := power.trans
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ lp))
      (by norm_num [FlagRun.σ]))
  refine ⟨growing zp lp ap j base cc ll zz cheap b,flag,?_,?_⟩
  · have n : L*z ≤ t^68 := (Nat.mul_le_mul ll zz).trans
      (by rw [←sq]; exact Nat.pow_le_pow_right gt (by decide))
    exact le_trans (by exact_mod_cast n : ((L*z:ℕ):ℝ) ≤ (t:ℝ)^68) m
  · exact (arity_scale base ll aa zz ww).trans
      ((Nat.cast_le (α := ℝ)).mp ((show ((t^68:ℕ):ℝ) ≤ ((L*d:ℕ):ℝ)^FlagRun.σ by
        rw [Nat.cast_pow]; exact m).trans (Nat.le_ceil _)))

end QIso.PrimeCuts

