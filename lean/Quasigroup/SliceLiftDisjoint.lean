import Quasigroup.SliceLiftReduction
import Quasigroup.SliceLiftIrrelevant

/-! A disjoint prime range gives the full residual interface from the structural cut and soluble-image routine alone. No volume bound or choice of block width enters this implication. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v
variable {G : Type u} [Group G] {I : Type u} [Fintype I] {D : I → Input G}
    {c d z L B m N : ℕ} {Z : QuotientScan.Result G}
    {E : ∀ i, (D i).Answer (rankCut d z)}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1860000

variable (D : I → Input G) (P : Parameters c d z L B)
    (large : 256*(allowance B z + 1)^3 < B*d^2)
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2650000
def disjoint (sep : ∀ i, m < (D i).p) :
    ResidualScan.Hard D d z L m (B*d^2) N := by
  intro K _ _ f _ Z w member ok size X _ bound τ p _ small _
  let e := w.alignment.iso
  letI := aligned_soluble e w
  exact (chart e P size).irrelevant τ ok bound p
    (fun i h => False.elim ((small.trans_lt (sep i.1)).ne h.symm))

end QIso.SliceLift

