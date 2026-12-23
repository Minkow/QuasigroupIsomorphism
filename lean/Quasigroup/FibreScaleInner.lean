import Quasigroup.FibreScaleReserve

/-! The spare factor of two in the exponent pays for the increased tariff at the enlarged order. Thus a single row fits at the original tariff. A whole second matrix search fits at the next one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
open FibreMeter
variable (w : Ready n c ε)
include w

def inner (n c : ℕ) (ε : ℝ) : Rate := ⟨n,c,ε⟩

omit w in
theorem coefficient (c : ℕ) : 32 ≤ ShearBill.coefficient 2 c := by
  unfold ShearBill.coefficient PositionScan.extra PositionScan.coefficient
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) (Factors.Common.exponent c)]

theorem discount :
    KnownBoard.fee (enlarge n ε) (BatchFee.step c) (tune ε) ≤ KnownBoard.fee n c ε := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [BatchFee.gap]
  have h := exponent_ge w.lifted.core.toWindow
  have p := mul_le_mul_of_nonneg_left (twice w) (KnownBoard.coeff_nn c)
  nlinarith [mul_le_mul_of_nonneg_right (coefficient c)
    (by linarith : 0 ≤ KnownBoard.exponent (enlarge n ε) (tune ε))]

theorem row_price :
    ((enlarge n ε+4:ℕ):ℝ) * NameBoard.budget (enlarge n ε) c (tune ε) ≤
      KnownBoard.fee n c ε := by
  have h := BatchFee.product w.lifted (k := 0) (Nat.zero_le _)
  rw [pow_zero,Nat.cast_one,one_mul,BatchRoot.unit] at h
  exact (le_add_of_nonneg_left zero_le_one).trans (h.trans (discount w))

theorem raise : KnownBoard.fee n c ε ≤ KnownBoard.fee n (BatchFee.step c) ε := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [BatchFee.gap]
  linarith [exponent_ge w.core.toWindow]

theorem nested (d : ℕ) :
    price (profile w.toReady d) (inner n c ε) ≤ KnownBoard.fee n (BatchFee.step c) ε := by
  refine (each w d (inner n c ε) (one w c)).trans ?_
  change base n ε ^ 10 * KnownBoard.fee n c ε ≤ _
  unfold base KnownBoard.fee
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_add (by norm_num),
    BatchFee.gap]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [exponent_ge w.core.toWindow]

end QIso.FibreScale

