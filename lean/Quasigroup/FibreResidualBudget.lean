import Quasigroup.FibreWindowPrice

/-! Use one common scale for rows, directions and the number of final-derived generators. This bounds counters for matrix dimensions and image tests independently of the coefficient prime. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing FibreScale KnownBoard Clifford PrimeCuts
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 320000
variable (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
include w

def bound (n : ℕ) (ε : ℝ) := n^(560*tableZ n ε^8)
def steps (n k : ℕ) := (6+k)*costLog n*costLog n

theorem bound_le : (bound n ε:ℝ) ≤ FibreScale.base n ε ^ 8 := by
  refine le_trans ?_ (FibreScale.calls w)
  apply Nat.cast_le.mpr
  unfold bound NameBoard.calls
  refine (Nat.pow_le_pow_left (binary w.core.big) _).trans ?_
  have hz := FibreLink.positive w.toReady
  have z : 560 ≤ tableZ n ε := le_trans (by decide : 560 ≤ 10^36) w.core.ready.largeZ
  have f : tableZ n ε ^ 15 ≤ costLog n := by
    exact_mod_cast w.core.ready.fit.trans (log_upper w.core.big)
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le hz,mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (tableZ n ε * tableZ n ε ^ 8)*tableZ n ε := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ z)
    _ = tableZ n ε ^ 10 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right hz (by decide : 10 ≤ 15)).trans f

include top in
theorem steps_le : (steps n k:ℝ) ≤ FibreScale.base n ε := by
  let R := FibrePrice.scale n k
  obtain ⟨(h : 6 ≤ R),_,e,f⟩ := FibrePrice.basics w.core.big k
  have s : 6+k ≤ R^2 := by nlinarith
  apply FibreScale.power w top _ (by decide : 4 ≤ 100)
  exact (Nat.mul_le_mul (Nat.mul_le_mul s e) e).trans_eq (by ring)

theorem large : FibreScale.base n ε ^ 20 ≤ KnownBoard.fee n c ε := by
  unfold FibreScale.base KnownBoard.fee
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right ((by norm_num : (20:ℕ) ≤ (32:ℝ)).trans
    (FibreScale.coefficient c)) (by linarith [exponent_ge w.core.toWindow])

end QIso.FibreResidual

