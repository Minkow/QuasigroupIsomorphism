import Quasigroup.AxisPlanPrice
import Quasigroup.PrimeCutsAxes

/-! Charge the exact size of a retained vector space. Its field degree occurs once in the volume identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisPlan
open SliceLift GridPanel CentralOrbit AxisProduct
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v w
variable {G : Type u} [Group G] {I : Type u} [Fintype I]
    {c d z L B m N : ℕ} {l : ℕ} (D : I → Input G) (E : ∀ i, (D i).Answer l)
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2580000
set_option synthInstance.maxSize 13900

def sizeAt (i : rows D E) := Nat.card (axes D E i).V

omit [Fintype I] in
theorem posAt (i : rows D E) : 0 < sizeAt D E i := Nat.card_pos

theorem total (vol : PrimeCuts.volume D ≤ 2^N) : ∏ i, sizeAt D E i ≤ 2^N := by
  have e := PrimeCuts.tuple D E
  rw [Wiring.Tuple,Nat.card_pi] at e
  exact e.le.trans ((PrimeCuts.points (D := D) E).trans vol)

end QIso.AxisPlan

