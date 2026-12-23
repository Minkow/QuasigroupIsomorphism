import Quasigroup.FibreScaleCalls
import Quasigroup.FibreScaleRoom
import Quasigroup.NameVisitInvoice

/-! The enlarged order fits a single copy of the outer exponential. This pays for any of the fixed powers used by the lifting tables and the record setup. -/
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
theorem enlarged : (enlarge n ε:ℝ) ≤ base n ε :=
  (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4)).trans
    ((NameVisit.reserve w.lifted).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (exponent w)))

theorem power {i q : ℕ} (e : i ≤ (FibrePrice.scale n k)^q) (h : q ≤ 100) :
    (i:ℝ) ≤ base n ε := by
  have a := (FibrePrice.basics w.core.big k).1
  have u := e.trans ((Nat.pow_le_pow_right (by omega) h).trans (scale w top))
  exact (Nat.cast_le.mpr u).trans (enlarged w)

omit top in
theorem setup :
    ((((2^(6*costLog n))^2:ℕ)):ℝ) ≤ base n ε := by
  have h : 2^costLog n ≤ n^2 := by
    rw [costLog,pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.log2_self_le (by have := w.core.big; omega)) w.core.big
  have q : n ≤ FibrePrice.scale n 0 := (Nat.le_add_right n 4).trans
    (FibrePrice.basics w.core.big _).2.1
  rw [Nat.mul_comm 6,pow_mul]
  have p : 2^costLog n ≤ (FibrePrice.scale n 0)^2 := h.trans (Nat.pow_le_pow_left q _)
  refine power w (k := 0) (Nat.zero_le _) ?_ (by decide : 24 ≤ 100)
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left p 6) 2).trans_eq (by ring)

theorem nodes :
    ((2 + 6*(costLog n * k * n):ℕ):ℝ) ≤ base n ε :=
  power w top ((Nat.le_mul_of_pos_right _
      (show 0 < FibreEntry.exponent n+2 by omega)).trans
    (FibrePrice.number w.core.big k)) (by decide)

end QIso.FibreScale

