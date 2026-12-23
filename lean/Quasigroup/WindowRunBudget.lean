import Quasigroup.WindowRunProgram

/-! Use an integral upper bound on the number of strict increases. It is within two units of the real bound and depends only on the length of the supplied list and the radius. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

def steps (n r : ℕ) := n.log2+1+(5*r+31)/32

def Input.finish [Fintype Ω] [DecidableEq G] [NeZero p] (T : Input Ω G p r) :=
  T.run (steps T.names.length r)

theorem steps_ge {n : ℕ} (h : 0 < n) :
    Real.logb 2 n + 5*(r:ℝ)/32 ≤ (steps n r:ℝ) := by
  have a : (n:ℝ) ≤ (2:ℝ)^(n.log2+1) := by exact_mod_cast Nat.lt_log2_self.le
  have c := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) a
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at c
  have e : 5*(r:ℝ)/32 ≤ (((5*r+31)/32:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : 5*r ≤ ((5*r+31)/32)*32)
  rw [steps,Nat.cast_add]
  exact add_le_add c e

theorem steps_le {n : ℕ} (h : 0 < n) :
    (steps n r:ℝ) ≤ Real.logb 2 n + 5*(r:ℝ)/32 + 2 := by
  have a : (2:ℝ)^n.log2 ≤ n := by exact_mod_cast (Nat.log2_self_le (n := n) (by positivity))
  have c := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) a
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at c
  have e : (((5*r+31)/32:ℕ):ℝ)*32 ≤ 5*(r:ℝ)+31 := by
    exact_mod_cast (by omega : ((5*r+31)/32)*32 ≤ 5*r+31)
  rw [steps,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith

end QIso.WindowRun

