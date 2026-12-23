import Quasigroup.ShearPlanPolicy

/-! There are at most twice the square of the rounding parameter many available prime digits on any normal flag. This includes height zero and modulus one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
open Carry Wiring PrimeCuts
universe u v w z
variable {I : Type u} (A : I → Axis.{u}) [Fintype I]
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 1600000
open FlagRun PositionScan
variable {d z L B H c a : ℕ} (b : ExplicitPosition.Budget A a (L*d))

open FlagShear Shifts
variable (s : View A) (normal : FlagBudget.Normal (bounds A (L*d)).budget s.flags.record)

def schedule :=
  chain s.flags.filtered (squarefree A) (divisor A) (field A b) b.ready.base
    (Nat.clog 2 (FlagBudget.height s.flags.record)) (Nat.le_pow_clog (by decide) _)

include normal in
theorem slots :
    Board.Series.slots _ (schedule A b s).val ≤ 2 * size (L*d)^2 := by
  rw [(schedule A b s).property]
  have height : FlagBudget.height s.flags.record ≤ 2*size (L*d) :=
    b.ready.short normal
  have a : Nat.clog 2 (FlagBudget.height s.flags.record) ≤ 2*size (L*d) :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (height.trans Nat.lt_two_pow_self.le)
  exact (Nat.mul_le_mul a (count (squarefree A) (modulus_bound A b.primes))).trans_eq (by ring)

end QIso.ShearPlan

