import Quasigroup.SmallMoveScale
import Quasigroup.SmallMoveMachine
import Quasigroup.PrimeCutsAllowance

/-! Both array search and the Schreier cap are below the same numerical budget. A power of the volume pays the permutation and primitive contributions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallMove
open Submodule Module Clifford
universe u v w t
open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} 
  {m l c d : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open PrimeCuts
variable {A L a z : ℕ}

theorem compact_arrays (P : Parameters c d z (2*L) A) (small : a ≤ L*d)
    (volume : p^a ≤ 2^(L*d)) (cube : 4*L^2*z^3 ≤ d) :
    p^(2*a*width a (rankCut d z)) ≤ 2^(2*L*d^2/z) := by
  have pos : 0 < rankCut d z := by have := P.high; omega
  have s := width_price P.positive pos small
  rw [Nat.mul_comm 2 a,mul_assoc,pow_mul]
  apply (Nat.pow_le_pow_left volume _).trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le P.positive).mpr
  calc
    _ ≤ L*d*(2*(4*L^2*z^2))*z := by gcongr
    _ = 2*L*d*(4*L^2*z^3) := by ring
    _ ≤ 2*L*d*d := Nat.mul_le_mul_left _ cube
    _ = _ := by ring

theorem cap_price (P : Parameters c d z L A) (small : a ≤ L*d)
    (volume : p^a ≤ 2^(L*d)) :
    cap p a (rankCut d z) ≤ 2^(2*L*d^2/z) := by
  let k := PrimeCuts.exponent (L*d) (rankCut d z)
  have w : PrimeCuts.exponent a (rankCut d z) ≤ k :=
    Nat.add_le_add_right (log_monotone small) _
  change p^(PrimeCuts.exponent a (rankCut d z)*a) ≤ _
  rw [Nat.mul_comm _ a,pow_mul]
  apply (Nat.pow_le_pow_left volume _).trans
  rw [←pow_mul,Nat.mul_comm (L*d)]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ w).trans P.exponent_price)

end QIso.SmallMove

