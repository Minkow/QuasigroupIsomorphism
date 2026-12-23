import Quasigroup.FibreScaleExponent
import Quasigroup.FibreLedgerBounds

/-! The power used at the inner order dominates both the growing k and fixed polynomial overheads. The proof uses the large-z hypothesis at the original order. -/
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

theorem stretch : 1000*(k+16) ≤ tableZ n ε ^ 7 := by
  let z := tableZ n ε
  have l : 2000 ≤ z := le_trans (by decide : 2000 ≤ 10^36) w.core.ready.largeZ
  have t : 16 ≤ z^6 := le_trans (by omega : 16 ≤ z) (Nat.le_self_pow (by decide) _)
  rw [pow_succ]
  exact (show 1000*(k+16) ≤ z^6 * 2000 by change k ≤ z^6 at top; omega).trans
    (Nat.mul_le_mul_left _ l)

theorem weight : 1000*((k:ℝ)+16) ≤ (tableZ n ε:ℝ)^7 := by
  exact_mod_cast stretch w top

theorem scale :
    (FibrePrice.scale n k)^100 ≤ enlarge n ε := by
  have b := w.core.big
  have f : n+4 ≤ n^3 := by
    have h : 4 ≤ n^2 := by nlinarith
    nlinarith
  have p : FibrePrice.scale n k ≤ n^(k+16) :=
    max_le (f.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine (Nat.pow_le_pow_left p 100).trans ?_
  rw [←pow_mul,Nat.mul_comm (k+16)]
  exact Nat.pow_le_pow_right (by omega) (by have := stretch w top; omega)

theorem degree :
    FibreAction.maximum n k ≤ enlarge n ε := by
  have b := (FibrePrice.basics w.core.big k).1
  exact (FibreLedger.width w.core.big k).trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 100)).trans (scale w top))

end QIso.FibreScale

