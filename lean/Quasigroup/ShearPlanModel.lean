import Quasigroup.ShearPlanPolicy
import Quasigroup.ExplicitPositionMethods

/-! Fill the transporter interface using the structural pair solver and the restricted shear policy on the actual plan built for each pair of masks. -/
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

open ExplicitPosition
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
variable {C : Type v} [Group C] {X : Type w} [MulAction C X] (M : Model C X A a)

def model (Z : Type z) : Model.Supply M b Z :=
  ⟨fun i => MatrixMeet.structural (A i) facts,
   fun S l r => (kit A b R facts P cap large).supply (M.build 1 S l r b)⟩

theorem correct {Z : Type z} (S : List C) (l r : X → Option Z) :
    (Schreier.reply ((model A b R facts P cap large M Z).colors S l r)).Correct
      (fun g => g ∈ Short.groupOf S ∧ ∀ x, l x = r (g • x)) :=
  (model A b R facts P cap large M Z).ok S l r

end QIso.ShearPlan

