import Quasigroup.KnownBoardBase
import Quasigroup.PrimeCutsEnvelope
import Quasigroup.LocatedCount

/-! The numerical interface for an ordinary comparison. Use two units of matrix volume, six for the sifting degree and six for the logarithmic kernel bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Geometry Clifford Factors
variable (big : 2 ≤ n)
include big

theorem log_upper : Real.logb 2 n ≤ (costLog n:ℝ) := by
  simpa [costLog] using Stack.bits (show 0 < n by omega)

omit big in
theorem of_log {r : ℕ} (p : 0 < r) (h : Real.logb 2 r ≤ (d:ℝ)) : r ≤ 2^d :=
  Nat.cast_le (α := ℝ) |>.mp <|
    (Real.logb_le_logb (by norm_num) (Nat.cast_pos.mpr p) (by positivity)).mp
      (h.trans_eq (logCount_two d).symm)

theorem binary : n ≤ 2^costLog n := of_log (by omega) (log_upper big)

theorem tuples (room : Carry.volume l ≤ 2 * Real.logb 2 n) :
    Carry.orders l ≤ 2^(2*costLog n) := by
  apply of_log (Carry.orders_pos _)
  rw [Carry.log_orders,Nat.cast_mul,Nat.cast_ofNat]
  exact room.trans (mul_le_mul_of_nonneg_left (log_upper big) (by norm_num))

theorem degree (size : Nat.card α ≤ n) (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    [Finite α] : Nat.card (Domain α l) ≤ 2^(6*costLog n) := by
  rw [Domain,Nat.card_sum,volume]
  have h := size.trans (binary big)
  have y := tuples big room
  have a := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show costLog n ≤ 2*costLog n by omega)
  refine (Nat.add_le_add (h.trans a) y).trans ?_
  rw [←two_mul,←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold costLog; omega)

theorem positions : (n+n^2)^2 ≤ 2^(6*costLog n) := by
  calc
    _ ≤ (n^3)^2 := Nat.pow_le_pow_left (by nlinarith [sq_nonneg (n-2:ℤ)]) _
    _ = n^6 := (pow_mul n 3 2).symm
    _ ≤ _ := by rw [Nat.mul_comm 6,pow_mul]; exact Nat.pow_le_pow_left (binary big) _

end QIso.KnownBoard

