import Quasigroup.PrimeCutsReserve
import Quasigroup.Uniform

/-! A dimension threshold independent of the matrix family and its coefficient bounds. Smallness of the upper exponent is imposed on the degree of one common polynomial. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {d z L A H c t W : ℕ}
set_option maxHeartbeats 460000
open Filter
variable {ε : ℝ} {n K C : ℕ}

def τ : ℝ := 0.0000000001
def capAt (d : ℕ) := ⌊(d:ℝ)^τ⌋₊

structure Window (d : ℕ) : Prop where
  positive : 0 < d
  base : 43 ≤ capAt d
  cheap : costLog d ≤ capAt d
  power : (capAt d:ℝ)^68 ≤ (d:ℝ)^FlagRun.σ
  flags : ∀ m : ℕ, d ≤ m → FlagRun.Room m (FlagRun.size m)

theorem cost_upper (dp : 0 < d) : (costLog d:ℝ) ≤ 1+Real.logb 2 d := by
  have u : (2:ℝ)^d.log2 ≤ d := by exact_mod_cast Nat.log2_self_le dp.ne'
  have v := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) u
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at v
  unfold costLog
  push_cast
  linarith

theorem windows : ∀ᶠ d : ℕ in atTop, Window d := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 FlagRun.room
  have hp : 0 < τ := by norm_num [τ]
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Budget.bits_dominated hp),
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (43:ℝ))] with d g b m j
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast b
  refine ⟨b,Nat.le_floor (by simpa using j : (↑(43:ℕ):ℝ) ≤ (d:ℝ)^τ),
    Nat.le_floor ((cost_upper b).trans m),?_,fun _ e => hr _ (g.trans e)⟩
  apply le_trans (pow_le_pow_left₀ (by positivity)
    (show (capAt d:ℝ) ≤ (d:ℝ)^τ from Nat.floor_le (by positivity)) 68)
  rw [←Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le h (by norm_num [τ,FlagRun.σ])

theorem Window.use (r : Window d)
    (ll : L ≤ capAt d) (aa : A ≤ capAt d) (zz : z ≤ capAt d)
    (ww : W ≤ capAt d) (cc : c ≤ capAt d)
    (lp : 0 < L) (ap : 0 < A) (zp : 0 < z) :
    Parameters c d z L A ∧ Space d z L A W :=
  reserve r.base ll aa zz ww lp ap zp cc r.cheap r.positive r.power
    (r.flags _ (Nat.le_mul_of_pos_left _ lp))

end QIso.PrimeCuts

