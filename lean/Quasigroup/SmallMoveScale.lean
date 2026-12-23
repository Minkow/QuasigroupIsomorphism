import Quasigroup.SmallMoveLocal
import Quasigroup.PrimeCutsParameters

/-! The primitive scan fits the same budget for a growing choice of z. No uniform price of a group operation is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallMove
open Submodule Module Clifford
universe u v w t
open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p} {N : Subgroup Q.Marginal}
  {m l c d : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open PrimeCuts
variable {A L a z : ℕ}

theorem block_room (P : Parameters c d z (2*L) A) (small : a ≤ L*d) :
    needed c a ≤ (rankCut d z)^2/2 ∧ 8*a ≤ (rankCut d z)^2/2 := by
  let k := max (costLog (2*L*d)) (max 35 c)
  have h : 2*a ≤ 2*L*d := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ small
  have x : max (costLog a) (max 5 c) ≤ k :=
    max_le_max (log_monotone (by omega)) (max_le_max (by decide) le_rfl)
  have y : 8 ≤ k := by dsimp [k]; omega
  constructor
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [needed, mul_assoc, Nat.mul_comm a 2]
    exact (Nat.mul_le_mul x h).trans P.fit
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [mul_assoc, Nat.mul_comm a 2]
    exact (Nat.mul_le_mul y h).trans P.fit

theorem width_price (zp : 0 < z) (dl : 0 < rankCut d z) (small : a ≤ L*d) :
    width a (rankCut d z) ≤ 4*L^2*z^2 := by
  have h := small.trans (Nat.mul_le_mul_left _ (rounded zp).1)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2) dl)
  calc
    _ ≤ 4*a^2 := Nat.div_mul_le_self _ _
    _ ≤ 4*(L*(rankCut d z*z))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by ring

omit [Fact p.Prime] in
theorem array_price (P : Parameters c d z (2*L) A) (small : a ≤ L*d)
    (volume : p^a ≤ 2^(L*d)) (cube : z^3 ≤ d) :
    p^(2*a*width a (rankCut d z)) ≤ 2^(8*L^3*d^2/z) := by
  have pos : 0 < rankCut d z := by have := P.high; omega
  have s := width_price P.positive pos small
  rw [Nat.mul_comm 2 a,mul_assoc,pow_mul]
  apply (Nat.pow_le_pow_left volume _).trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le P.positive).mpr
  calc
    _ ≤ L*d*(2*(4*L^2*z^2))*z := by gcongr
    _ = 8*L^3*d*z^3 := by ring
    _ ≤ 8*L^3*d*d := Nat.mul_le_mul_left _ cube
    _ = _ := by ring

end QIso.SmallMove

