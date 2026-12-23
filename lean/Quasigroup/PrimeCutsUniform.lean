import Quasigroup.PrimeCutsExponent

/-! Choose one reciprocal exponent before the order, the group and all positions. This packages the branch price together with every reserve needed by the support and flag theorems. -/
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

structure Uniform (K C c L n : ℕ) (ε : ℝ) : Prop where
  ready : Geometry.ZScale.Ready n (tableZ n ε)
  exponent_bound : ((2*L*costLog n^2/tableZ n ε:ℕ):ℝ) ≤
    16*(L:ℝ)*(Real.logb 2 n)^((2:ℝ)-ε)
  inputs : ∀ A W, 0 < A → A ≤ envelope K C (tableZ n ε) (costLog n) →
    W ≤ envelope K C (tableZ n ε) (costLog n) →
    Parameters c (costLog n) (tableZ n ε) L A ∧ Space (costLog n) (tableZ n ε) L A W

theorem uniform (K C c L : ℕ) (lp : 0 < L) (ep : 0 < ε) (sm : ε < margin C) :
    ∀ᶠ n : ℕ in atTop, Uniform K C c L n ε := by
  have e := sm.le.trans (narrow C)
  have t : ε ≤ 1/15 := e.trans (by norm_num [τ])
  have u := ((tendsto_rpow_atTop (show 0 < τ by norm_num [τ])).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp dimensions_tend))
  filter_upwards [dominates K C ep sm,Geometry.ZScale.eventually_ready ep t,
    dimensions_tend.eventually windows,u.eventually (eventually_ge_atTop (↑(max L c):ℝ))]
    with n h b r q
  have a : max L c ≤ capAt (costLog n) := Nat.le_floor q
  have big : 0 < n := lt_of_lt_of_le (by decide) b.lowerN
  have z : tableZ n ε ≤ capAt (costLog n) :=
    (integer_scale big ep).trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ costLog n from Nat.succ_pos _)) e))
  exact ⟨b,index_exponent b.lowerN ep (t.trans (by norm_num)) L,fun _ _ ap am wm =>
    r.use (le_trans (le_max_left _ _) a) (am.trans h) z (wm.trans h)
      (le_trans (le_max_right _ _) a) lp ap b.largeZ.pos⟩

theorem common_exponent (C : ℕ) :
    ∃ h : ℕ, 0 < h ∧ ∀ (K c L : ℕ), 0 < L →
      ∀ᶠ n : ℕ in atTop, Uniform K C c L n (h:ℝ)⁻¹ := by
  obtain ⟨h,p,s⟩ := choose C
  exact ⟨h,p,fun K c L lp => uniform K C c L lp (by positivity) s⟩

end QIso.PrimeCuts

