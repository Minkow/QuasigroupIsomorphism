import Quasigroup.FibreScalePay
import Quasigroup.FibreScaleDrive
import Quasigroup.FibreLedgerReserve

/-! The number of nodes multiplies the measured projection price. Reconstruction and construction together cost at most one extra copy of the outer exponential. -/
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
variable (w : Ready n c ε)
include w
variable (top : k ≤ tableZ n ε ^ 6)
include top

omit top in
theorem return_fee (j : ℕ) :
    base n ε + base n ε * (base n ε ^ 10 * KnownBoard.fee n j ε) ≤
      NameBoard.budget n j ε := by
  let R := base n ε
  let F := KnownBoard.fee n j ε
  have p : 2 ≤ R := two w
  have q : 1 ≤ F := one w j
  have u : R ≤ R^11 * F := (le_self_pow₀ (by linarith : 1 ≤ R) (by decide : 11 ≠ 0)).trans
    (le_mul_of_one_le_right (by positivity) q)
  calc
    _ = R + R^11 * F := by ring
    _ ≤ 2 * (R^11 * F) := by linarith
    _ ≤ R^6 * (R^11 * F) := mul_le_mul_of_nonneg_right
      (p.trans (le_self_pow₀ (by linarith) (by decide))) (by positivity)
    _ = F * R^17 := by ring
    _ = _ := by
      unfold R F base NameBoard.budget KnownBoard.fee
      rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring

theorem reserve {scans cost links : ℕ} (a : scans ≤ FibrePrice.count n k)
    (b : cost ≤ (FibrePrice.scale n k)^66)
    (h : links ≤ (2 + 6*(costLog n*k*n)) *
      ⌊FibreMeter.price (profile w.toReady k) (rate n c ε)⌋₊) :
    ((scans * FibrePrice.per n k + cost + links : ℕ):ℝ) ≤
      NameBoard.budget n (BatchFee.step c) ε := by
  have u := power w top ((Nat.add_le_add (Nat.mul_le_mul_right _ a) b).trans
    (FibreLedger.combined w.core.big k)) (by decide)
  have v := (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_mul] at v
  have f := each w k (rate n c ε) (one w (BatchFee.step c))
  have t := v.trans (mul_le_mul (nodes w top)
    ((Nat.floor_le (FibreMeter.nonneg _ _)).trans f) (by positivity) (by linarith [two w]))
  rw [Nat.cast_add]
  exact (add_le_add u t).trans (return_fee w _)

end QIso.FibreScale

