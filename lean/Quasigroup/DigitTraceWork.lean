import Quasigroup.DigitTraceLog

/-! Bound the sum of all counters, keeping the original digit log. No product by the number of flag factors is taken. -/
noncomputable section
set_option autoImplicit false
namespace QIso.DigitTrace
open CallCost MatrixCost PositionScan
variable {n b t h : ℕ}
set_option maxHeartbeats 1250000

namespace Log
variable {a : Prices}

theorem no_requests (x : Log 0 a) : x.detail.requests = 0 ∧ x.detail.work = 0 := by
  have h := x.detail.fits.trans (show x.fees.sum ≤ 0 by rw [x.unused]; exact le_rfl)
  have k := x.detail.limit
  rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at k
  exact ⟨Nat.eq_zero_of_le_zero h,Nat.eq_zero_of_le_zero k⟩

theorem covered (x : Log n a) :
    x.fees.sum + x.detail.requests + x.detail.work ≤ (2+a.matrix)*x.fees.sum := by
  rw [Nat.add_mul,two_mul]
  exact Nat.add_le_add (Nat.add_le_add_left x.detail.fits _) x.detail.total

theorem factor (x : Log n ⟨b,2^(22*h)⟩) (pos : 0 < h) (t : ℕ) :
    t + x.fees.sum + x.detail.requests + x.detail.work ≤
      (t+x.fees.sum)*2^(23*h) := by
  have ex : 2 ≤ 2^(22*h) := Nat.le_self_pow (by omega) _
  have z : 2+2^(22*h) ≤ 2^(23*h) := by
    apply (Nat.add_le_add_right ex _).trans
    rw [←two_mul,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.add_mul]
  have old : t ≤ t*2^(23*h) := Nat.le_mul_of_pos_right _ (by positivity)
  have s := x.covered.trans ((Nat.mul_le_mul_right _ z).trans_eq (Nat.mul_comm _ _))
  exact le_trans (by omega : _ ≤ t+(x.fees.sum+x.detail.requests+x.detail.work))
    (Nat.add_le_add old s)

end Log

end QIso.DigitTrace

