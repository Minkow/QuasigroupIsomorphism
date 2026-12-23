import Quasigroup.PositionScanAccount
import Quasigroup.PositionScanExponent

/-! Reserve the exact number of digit calls times the coset cap for their residual work. The multiplicative loss in the final bound is one extra index. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open PrimeCuts Clifford
universe u
variable {d z L B c W x t h n : ℕ}
set_option maxHeartbeats 830000
variable {ε : ℝ} {K C : ℕ}

namespace Receipt
variable {G : Type u} (o : Receipt G)

def allowance (q : ℕ) := o.terminal + o.digits + o.digits*q

theorem sufficient (q : ℕ) (calls : List ℕ) (n : calls.length ≤ o.digits)
    (per : ∀ k ∈ calls, k ≤ q) : o.terminal+o.digits+calls.sum ≤ o.allowance q := by
  have le : calls.sum ≤ calls.length*q := by
    induction calls with
    | nil => simp
    | cons x l ih =>
      rw [List.forall_mem_cons] at per
      rw [List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (by simp only [List.length_cons] at n; omega) per.2) per.1
  exact Nat.add_le_add_left (le.trans (Nat.mul_le_mul_right q n)) _

theorem expansion (k j : ℕ) (v : o.terminal+o.digits ≤ 2^k) :
    o.allowance (2^j) ≤ 2^(k+j+1) := by
  have a := le_trans (Nat.le_add_left o.digits o.terminal) v
  have y : 2^k ≤ 2^(k+j) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [allowance,pow_succ,Nat.mul_two,pow_add]
  exact Nat.add_le_add (v.trans (by rw [← pow_add];exact y)) (Nat.mul_le_mul_right _ a)
end Receipt

end QIso.PositionScan

