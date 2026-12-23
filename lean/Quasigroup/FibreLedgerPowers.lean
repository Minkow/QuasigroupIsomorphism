import Quasigroup.FibreLedgerPrice

/-! A coarse universal exponent suffices for both the orbit tables and the stabilizer chains. Each input inequality is in the current scale. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLedger
open FibreAction
universe u
variable {n k c R M d b w q : ℕ} {ε : ℝ}
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 18000
variable (r : 6 ≤ R)
include r

theorem grow {j : ℕ} : 5 * R^j ≤ R^(j+1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

theorem candidates (hw : w ≤ R^12) (hq : q ≤ R^4) :
    q + 2*w*(w+1) ≤ R^25 := by
  have u : 1 ≤ R^12 := Nat.one_le_pow _ _ (by omega)
  have v : q ≤ R^24 := hq.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have y : 2*w*(w+1) ≤ 4*R^24 := (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw)
    (by omega : w+1 ≤ 2*R^12)).trans_eq (by ring)
  exact (show _ ≤ 5*R^24 by omega).trans (grow r)

theorem sift (hb : b ≤ R^6) (hw : w ≤ R^12) (hq : q ≤ R^4) :
    Sims.perBuild b w q ≤ R^56 := by
  have u : 1 ≤ R^12 := Nat.one_le_pow _ _ (by omega)
  have y : 2*w+1 ≤ R^13 := (by omega : 2*w+1 ≤ 5*R^12).trans (grow r)
  exact (Nat.mul_le_mul (Nat.mul_le_mul hw (candidates r hw hq)) (Nat.mul_le_mul hb y)).trans_eq
    (by ring)

theorem orbit (hm : M ≤ R^5) (hu : d ≤ R^2) : M*(M*tourFee M d) ≤ R^28 := by
  have u : 1 ≤ R^5 := Nat.one_le_pow _ _ (by omega)
  have x : M ≤ R^17 := hm.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have y : (M+1)*(2*d*M*M) ≤ 4*R^17 :=
    (Nat.mul_le_mul (by omega : M+1 ≤ 2*R^5) (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hm) hm)).trans_eq (by ring)
  have f : tourFee M d ≤ R^18 := (by unfold tourFee; omega : tourFee M d ≤ 5*R^17).trans
    (grow r)
  exact (Nat.mul_le_mul hm (Nat.mul_le_mul hm f)).trans_eq (by ring)
end QIso.FibreLedger

