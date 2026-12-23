import Quasigroup.ShearPlanTask
import Quasigroup.ShearPlanDimensions
import Quasigroup.AxisPlanReceipt

/-! Use the same restricted matrix procedure for every subgroup of the grouped axes. The degree, characteristic cutoff and intermediate position cap have separate roles. -/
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
open Tensor.Problem FlagScan
variable (R : SmallMove.Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (P : Parameters c d z L B) (cap : L^2 ≤ B)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 295000
set_option synthInstance.maxSize 16700

def rows : ∀ j, Deck (inputs A j).V := fun _ => ResidualScan.allPoints _

def keys : Deck (Keys A) := ResidualScan.allPoints _

def hard : ResidualScan.Hard (inputs A) d z L (2^(L*d)) (B*d^2)
    (2^(units (L*d))) := by
  let m := AxisPlan.capacity d L 1
  intro K _ _ f inj
  exact AxisPlan.hard (inputs A) P large (X := Tuple A) (U := MatrixMeet.first A) (r := m) (by unfold m AxisPlan.capacity; omega)
    (by unfold m AxisPlan.capacity; omega) (MatrixMeet.first_ok A)
    (b.total.trans (Nat.pow_le_pow_right (by decide) (by unfold m AxisPlan.capacity; omega)))
    ((volume_eq A).le.trans b.total) facts f inj

def policy (J : Subgroup (Changes A)) :
    Adic.Policy J (B*d^2) (2^(L*d)) (2^(units (L*d))) := by
  letI := Wiring.finite A
  exact ResidualScan.policy (inputs A) (rows A) (keys A) R facts.primitive
    ((volume_eq A).le.trans b.total) P (separated A) (soluble A) (order A b cap)
    (MatrixMeet.first A) (MatrixMeet.first_ok A) b.total J (hard A b facts P large)

abbrev bounds (x : ℕ) := configure x (modulus A) (size x)

def kit : Kit A (bounds A (L*d)) (B*d^2) (2^(L*d)) (2^(units (L*d))) where
  policy s := policy A b R facts P cap large s.flags.stabilizer
  small := small A b cap
  modulus := field A b
  positions := Nat.pow_le_pow_right (by decide) (positions b.room)

end QIso.ShearPlan

