import Quasigroup.AxisPlanVolume

/-! Supply the panel on the actual quotient of each perfect coordinate preimage, for an arbitrary alignment admitted in the prime scan. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisPlan
open SliceLift GridPanel CentralOrbit AxisProduct
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v w
variable {G : Type u} [Group G] {I : Type u} [Fintype I]
    {c d z L B m N : ℕ} (D : I → Input G) (E : ∀ i, (D i).Answer (rankCut d z))
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2580000
set_option synthInstance.maxSize 13900

variable (P : Parameters c d z L B)
    (large : 256*(allowance B z + 1)^3 < B*d^2)
    {Y : Type u} [Group Y] [Finite Y]
    (π : Y →* ∀ i : rows D E, component D E i.1 i.2)
    (h : Chart π (primeAt D E) (B*d^2) (allowance B z))

omit [Fintype I] in
def actual (i : rows D E) :
    Plan (roof π (B*d^2) i) (primeAt D E i) (B*d^2) (allowance B z) (sizeAt D E i) large :=
  Classical.choice (trimmed (p := (D i.1).p) large P.high P.separation P.ratio
    ((E i.1).U i.2).A ((E i.1).A.rank i.2) (roof π (B*d^2) i) (h.onto_roof i)
    (h.central_perfect i) (Separation.InnerLayer.central _))

end QIso.AxisPlan

