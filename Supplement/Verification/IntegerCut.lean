import Quasigroup.ZDensity
import Mathlib.Data.Nat.Find

/-!
# Exact floor for a reciprocal exponent

The integer test uses the floor of the binary logarithm, including
at powers of two. We keep the arity and order quantifiers separate
from this computation. No table enumeration or real comparison occurs
in the integer definition.
-/
set_option autoImplicit false
namespace QIso.Supplement.Verification
variable {n h : ℕ}

def orderCut (n h : ℕ) : ℕ :=
  Nat.findGreatest (fun j => j^h ≤ n.log2) n.log2

theorem floor_log (hn : 0 < n) (j : ℕ) :
    (j : ℝ) ≤ Real.logb 2 n ↔ j ≤ n.log2 := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr hn),Real.rpow_natCast,
    Nat.le_log2 hn.ne']
  norm_cast

theorem le_exponent (hn : 0 < n) (hh : 0 < h) (j : ℕ) :
    j ≤ Geometry.ZScale.exponent n (1/(h:ℝ)) ↔ j^h ≤ n.log2 := by
  have pos : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  rw [Geometry.ZScale.exponent,one_div,Nat.le_floor_iff (Real.rpow_nonneg pos _),
    ←pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg pos _) hh.ne',
    Real.rpow_inv_natCast_pow pos hh.ne',←Nat.cast_pow,floor_log hn]

theorem cut_test (hh : 0 < h) :
    orderCut n h ^ h ≤ n.log2 ∧ n.log2 < (orderCut n h+1)^h := by
  let P := fun j : ℕ => j^h ≤ n.log2
  have t : P 0 := by simp [P,zero_pow hh.ne']
  have first := Nat.findGreatest_spec (P := P) (Nat.zero_le n.log2) t
  refine ⟨first,lt_of_not_ge fun e => ?_⟩
  have j : orderCut n h + 1 ≤ n.log2 := (Nat.le_self_pow hh.ne' _).trans e
  exact (Nat.not_succ_le_self _) (Nat.le_findGreatest (P := P) j e)

theorem orderCut_eq (hn : 0 < n) (hh : 0 < h) :
    orderCut n h = Geometry.ZScale.exponent n (1/(h:ℝ)) := by
  have a := cut_test (n := n) hh
  exact Nat.le_antisymm ((le_exponent hn hh _).mpr a.1)
    (le_of_not_gt fun t => a.2.not_ge ((le_exponent hn hh _).mp t))

theorem unique_test (hh : 0 < h) (j : ℕ) :
    j = orderCut n h ↔ j^h ≤ n.log2 ∧ n.log2 < (j+1)^h := by
  constructor
  · rintro rfl
    exact cut_test hh
  intro t
  have s := cut_test (n := n) hh
  exact Nat.le_antisymm (le_of_not_gt fun u =>
    s.2.not_ge ((Nat.pow_le_pow_left u _).trans t.1)) (le_of_not_gt fun u =>
    t.2.not_ge ((Nat.pow_le_pow_left u _).trans s.1))

end QIso.Supplement.Verification
