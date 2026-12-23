import Quasigroup.PrimeCutsAllowance

/-! A sufficient growing-parameter test. The order coefficient is allowed to grow as far as the dimension parameter. All exponents in this comparison are absolute. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Clifford
universe u v w
variable {d z L A c l : ℕ}
set_option maxHeartbeats 480000

variable {R : ℕ}

theorem logs (d R : ℕ) (pos : 0 < d) (cheap : costLog d ≤ R)
    (k : ℕ) (h : k ≠ 0) : costLog (d^k) ≤ R*k := by
  have a : d < 2^R := lt_of_lt_of_le (show d < 2^costLog d from Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) cheap)
  apply Nat.succ_le_of_lt
  rw [Nat.log2_lt (Nat.pow_pos pos).ne',pow_mul]
  exact Nat.pow_lt_pow_left a h

theorem growing (zp : 0 < z) (lp : 0 < L) (ap : 0 < A)
    (ab : A ≤ d) (base : 43 ≤ R) (cc : c ≤ R) (ll : L ≤ R) (zz : z ≤ R)
    (cheap : costLog d ≤ R) (room : R^5 ≤ d) :
    Parameters c d z L A := by
  have pos : 0 < d := ap.trans_le ab
  have u : R ≤ d := (Nat.le_self_pow (by decide : 5 ≠ 0) R).trans room
  have l : costLog (L*d) ≤ R*2 :=
    (log_monotone (show L*d ≤ d^2 by rw [sq]; exact Nat.mul_le_mul_right _ (ll.trans u))).trans
      (logs d R pos cheap 2 (by decide))
  have t : costLog (A*d^2) ≤ R*3 :=
    (log_monotone (show A*d^2 ≤ d^3 by rw [pow_succ' d 2]; exact Nat.mul_le_mul_right _ ab)).trans
      (logs d R pos cheap 3 (by decide))
  refine ⟨zp,lp,ap,?_,?_⟩
  · calc
      _ ≤ (R*2)*R*R^2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) ll) (Nat.pow_le_pow_left zz _)
      _ = 2*R^4 := by ring
      _ ≤ R*R^4 := Nat.mul_le_mul_right _ (by omega)
      _ = R^5 := by ring
      _ ≤ d := room
  calc
    _ ≤ (49*R)*R := Nat.mul_le_mul (by omega) zz
    _ = 49*R^2 := by ring
    _ ≤ R^2*R^2 := Nat.mul_le_mul_right _ ((by decide : 49 ≤ 43^2).trans
      (Nat.pow_le_pow_left base _))
    _ = R^4 := by ring
    _ ≤ R^5 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ d := room

end QIso.PrimeCuts

