import Quasigroup.SliceLiftAligned
import Quasigroup.ResidualScanAlignment
import Quasigroup.ResidualScanPolicy

/-! Instantiate the residual interface by the actual aligned image. The remaining oracle is called only for sections with an active row of the matching characteristic. -/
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
set_option maxHeartbeats 630000
def Remaining (m N : ℕ) :=
  ∀ {K : Type u} [Group K] [Finite K] (f : K →* G), Function.Injective f →
    ∀ (Z : QuotientScan.Result K) (w : ResidualScan.Separated (ResidualScan.restrict D f) Z d z L),
    ∀ member : Z.J → List Z.J → Bool, (∀ g T, member g T = true ↔ g ∈ groupOf T) →
    ∀ size : Nat.card Z.J ≤ 2^(B*d^2),
    ∀ {X : Type u} [Finite X], Nat.card X ≤ N →
    ∀ (τ : Z.J →* Equiv.Perm X) (p : ℕ) [Fact p.Prime], p ≤ m →
      ¬IsSolvable τ.range →
    ∀ E : ∀ i, ((ResidualScan.restrict D f) i).Answer (rankCut d z),
    ∀ h : Z.J = Isolation.joint (projections (ResidualScan.restrict D f) E),
    ∀ e : Z.data.view.range ≃*
      (∀ i : rows (ResidualScan.restrict D f) E, component (ResidualScan.restrict D f) E i.1 i.2),
    (∀ x : Z.J, e (Z.data.view.rangeRestrict x) =
      PrimeCuts.map (ResidualScan.restrict D f) E (Subgroup.inclusion h.le x)) →
    (∃ i, primeAt (ResidualScan.restrict D f) E i = p) →
    letI := aligned_soluble e w
    (chart e P size).Active large τ p

def reduce (h : Remaining D P large m N) : ResidualScan.Hard D d z L m (B*d^2) N := by
  intro K _ _ f inj Z w member ok size X _ bound τ p _ small nonsol
  let E := w.alignment.rowsAt
  let e := w.alignment.iso
  letI := aligned_soluble e w
  refine (chart e P size).prepared large τ ok bound ?_
  by_cases hit : ∃ i, primeAt (ResidualScan.restrict D f) E i = p
  · exact h f inj Z w member ok size bound τ p small nonsol E w.alignment.eq e w.alignment.law hit
  exact (chart e P size).no_rows large τ (fun i ri => hit ⟨i,ri.symm⟩)

end QIso.SliceLift

