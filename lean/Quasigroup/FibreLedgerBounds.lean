import Quasigroup.FibreLedgerPrice
import Quasigroup.FibrePriceCount

/-! Keep the scale uniform in the tuple length. In particular the exponent of a polynomial in the action degree never depends on that length. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLedger
open Clifford FibrePrice FibreAction
universe u
variable {n k c R M d b w q : ℕ} {ε : ℝ}
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 18000
theorem absorb {a j : ℕ} (h : a ≤ R) : a * R^j ≤ R^(j+1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ h

theorem width (big : 2 ≤ n) (k : ℕ) : maximum n k ≤ (scale n k)^5 := by
  let S := scale n k
  obtain ⟨(r : 6 ≤ S),x,y,z⟩ := basics big k
  have p : n ≤ S := by omega
  have h : n^k ≤ S := le_max_right _ _
  have m : costLog n*k*n ≤ S^3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul y z) p).trans_eq (by ring)
  have g : costLog n*k*n+1 ≤ 2*S^3 := by nlinarith [Nat.one_le_pow 3 S (by omega)]
  have w : (costLog n*k*n+1)*n^k ≤ 2*S^4 := (Nat.mul_le_mul g h).trans_eq (by ring)
  have a : n ≤ S^4 := p.trans (Nat.le_self_pow (by decide) _)
  have b : n^2 ≤ S^4 := (Nat.pow_le_pow_left p _).trans (Nat.pow_le_pow_right
    (by omega : 0 < S) (by decide))
  exact (Nat.add_le_add (Nat.add_le_add a b) w).trans
    (by change S^4+S^4+2*S^4 ≤ S^5; rw [show S^5 = S * S^4 from pow_succ' _ _]; nlinarith [Nat.mul_le_mul_right (S^4) r])

theorem size (big : 2 ≤ n) (k : ℕ) :
    FibreEntry.exponent n + 2*(n*n^k) ≤ (scale n k)^4 := by
  let S := scale n k
  obtain ⟨(r : 6 ≤ S),x,y,_⟩ := basics big k
  have p : n ≤ S := by omega
  have h : n^k ≤ S := le_max_right _ _
  have first : 6*costLog n*costLog n ≤ 6*S^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ y) y).trans_eq (by ring)
  have second : costLog n*n ≤ S^2 := (Nat.mul_le_mul y p).trans_eq (by ring)
  have third : n*n^k ≤ S^2 := (Nat.mul_le_mul p h).trans_eq (by ring)
  have cap := Nat.mul_le_mul_right (S^2) (by nlinarith : 9 ≤ S^2)
  rw [FibreEntry.exponent]
  change _ ≤ S^4
  nlinarith
end QIso.FibreLedger

