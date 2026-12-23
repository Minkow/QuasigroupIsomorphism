import Quasigroup.TwoTables
import Quasigroup.SceneAlphabet

/-! Explicit finite bounds for the short-sum deficit and the
number of retained orbit indices. All logarithms are binary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Estimates
open Entropy Window
variable {m C b E x y q u v j k z : ℕ}

theorem multiplicity (low : m ≤ 2*C^2*(u*C^(b+2))) : m ≤ 2*C^(b+4)*u := by
  rw [show b+4 = 2+(b+2) by omega,pow_add]
  exact low.trans_eq (by ring)

theorem doubling (hc : 2 ≤ C) (low : m ≤ 2*C^2*(u*C^(b+2)))
    (high : v ≤ m*C^E) (letters : x = 1+(q-1)*u) (pairs : y ≤ 1+(q-1)*v) :
    y ≤ (2*C^(b+4+E))*x := by
  have h : v ≤ 2*C^(b+4+E)*u := by
    apply high.trans
    refine (Nat.mul_le_mul_right _ (multiplicity low)).trans_eq ?_
    rw [pow_add]; ring
  have h' : 1 ≤ 2*C^(b+4+E) := Nat.succ_le_of_lt (by have : 0 < C := (by omega); positivity)
  rw [letters]
  refine pairs.trans ((Nat.add_le_add h' (Nat.mul_le_mul_left (q-1) h)).trans_eq ?_)
  ring

theorem letters_above (hm : 0 < m) (bound : q < 2*C^3) (upper : u ≤ m)
    (letters : x = 1+(q-1)*u) : x ≤ 2*C^3*m := by
  rw [letters]
  have h : q-1+1 ≤ 2*C^3 := by omega
  exact (Nat.add_le_add hm (Nat.mul_le_mul_left (q-1) upper)).trans
    (by rw [add_comm m,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h)

theorem log_times (hc : 0 < C) (hz : 0 < z) (h : z ≤ 2*C^k*x) :
    Real.logb 2 (z:ℝ) ≤ 1 + k*Real.logb 2 (C:ℝ) + Real.logb 2 (x:ℝ) := by
  have hx : 0 < x := Nat.pos_of_mul_pos_left (hz.trans_le h)
  have e : (z:ℝ) ≤ 2*(C:ℝ)^k*x := by exact_mod_cast h
  have l := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) e
  rwa [Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by norm_num)
    (by positivity),Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at l

theorem retain (hc : 0 < C) (hm : 0 < m) (live : m ≤ 2*C^2*u) (hit : u ≤ j*x) :
    Real.logb 2 (m:ℝ) ≤ 1 + 2*Real.logb 2 (C:ℝ) +
      Real.logb 2 (j:ℝ) + Real.logb 2 (x:ℝ) := by
  have hjx := Nat.pos_of_mul_pos_left (hm.trans_le live) |>.trans_le hit
  have hj := Nat.pos_of_mul_pos_right hjx
  have hx := Nat.pos_of_mul_pos_left hjx
  have e := log_times hc hm (live.trans (Nat.mul_le_mul_left _ hit))
  rw [Nat.cast_mul,Real.logb_mul (by positivity) (by positivity)] at e
  norm_num at e
  linarith

end QIso.Geometry.Estimates
