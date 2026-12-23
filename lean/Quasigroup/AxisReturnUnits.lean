import Quasigroup.AxisReturnFuel
import Quasigroup.AxisScaleStage

/-! Count mixed calls, matrix requests and the work inside the matrix requests separately. The second restriction pays once for each participating representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisReturn
open Clifford PrimeCuts AxisScale
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 18200
set_option synthInstance.maxHeartbeats 307000

variable (w : FibreScale.Ready n c ε)
include w

theorem fuel_le : (fuel n ε:ℝ) ≤ FibreScale.base n ε ^ 32 := by
  rw [fuel,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,FibreScale.base,
    ←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have q := w.core.setup.budget.exponent_bound
  rw [Nat.cast_ofNat] at q
  rw [KnownBoard.exponent,Nat.cast_ofNat]
  exact q.trans_eq (by ring)

variable {G : Type u} [Group G] [Finite G] {S : Set G} {i : ℕ}
    (r : Counted S (AxisScale.limit n i ε) (unitCost n ε))

def work {S : Set G} {b e : ℕ} (r : Counted S b e) :=
  r.count.val + r.bill.requests + r.bill.work

omit [Finite G] in
theorem work_le : work r ≤ 3 * i * (fuel n ε)^2 := by
  have p : 0 < unitCost n ε := by unfold unitCost; positivity
  have g : r.count.val ≤ AxisScale.limit n i ε := Nat.le_of_lt_succ r.count.isLt
  have h := g.trans (Nat.le_mul_of_pos_right _ p)
  have v : r.bill.work ≤ AxisScale.limit n i ε * unitCost n ε :=
    r.bill.total.trans ((Nat.mul_le_mul_left _ g).trans_eq (Nat.mul_comm _ _))
  have a : AxisScale.limit n i ε * unitCost n ε ≤ i*(fuel n ε)^2 := by
    change i*(fuel n ε*2^(112*AxisScale.span n ε))*unitCost n ε ≤ _
    rw [mul_assoc,mul_assoc,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (combined w))
  rw [work,mul_assoc]
  have := r.bill.fits
  omega

end QIso.AxisReturn

