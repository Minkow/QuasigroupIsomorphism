import Quasigroup.KnownBoardPrice

/-! Pay one root, one request per visited representative and the complete charge for its restricted calculation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Geometry Filter
variable {x y q : ℝ}

def coefficient (c : ℕ) := ShearBill.coefficient 2 c + 3

def cost (n c : ℕ) (ε : ℝ) := (2:ℝ) ^ (coefficient c * exponent n ε)

theorem coeff_nn (c : ℕ) : 0 ≤ ShearBill.coefficient 2 c := by
  unfold ShearBill.coefficient PositionScan.extra PositionScan.coefficient
  positivity

theorem exponent_ge (w : Window n c ε) : 1 ≤ exponent n ε :=
  Real.one_le_rpow (Entropy.Window.lg_ge w.big)
    (sub_nonneg.mpr (w.small.le.trans ((narrow 0).trans (by norm_num [τ]))))

theorem sum_cost (L : List α) (f : α → ℕ) {p : ℝ} (le : ∀ i, (f i:ℝ) ≤ p) :
    (((L.map fun i => 1 + f i).sum:ℕ):ℝ) ≤ L.length * (1+p) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_add,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (add_le_add le_rfl (le i)) ih

theorem invoice (w : Window n c ε) :
    1 + (2:ℝ)^(exponent n ε)*(1+fee n c ε) ≤ cost n c ε := by
  have u := exponent_ge w
  have m : 1 ≤ (2:ℝ)^(exponent n ε) := Real.one_le_rpow (by norm_num) (by linarith)
  have h : 1 ≤ fee n c ε := Real.one_le_rpow (by norm_num)
    (mul_nonneg (coeff_nn _) (by linarith))
  have step : 1 ≤ (2:ℝ)^exponent n ε * fee n c ε := one_le_mul_of_one_le_of_one_le m h
  calc
    _ ≤ 4 * ((2:ℝ)^exponent n ε * fee n c ε) := by nlinarith
    _ = (2:ℝ)^(2 + exponent n ε + ShearBill.coefficient 2 c * exponent n ε) := by
      rw [fee,Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_two]
      ring
    _ ≤ cost n c ε := by
      unfold cost coefficient
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith

end QIso.KnownBoard

