import Quasigroup.AxisProductSupply
import Quasigroup.CutRouterActual

/-! Choose the alignment alone. Build the prepared solver from precisely the design and geometric table returned by the supplied construction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open SliceLift
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v w
variable {G : Type u} [Group G] {I : Type u} [Fintype I] {D : I → Input G}
    {c d z L B m N : ℕ} {Z : QuotientScan.Result G}
    {E : ∀ i, (D i).Answer (rankCut d z)}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1860000


variable (D : I → Input G) (P : Parameters c d z L B)
    (large : 256*(allowance B z + 1)^3 < B*d^2)
    {r n : ℕ}
set_option synthInstance.maxHeartbeats 276000
set_option maxHeartbeats 3520000
set_option synthInstance.maxSize 13600

variable {Y : Type w} [MulAction G Y] [Finite Y] {U : List Y}
    (base : Sims.Base (⊤ : Subgroup G) U) (pts : Nat.card Y ≤ 2^r)
    (vol : PrimeCuts.volume D ≤ 2^(L*d)) (facts : ClassicalFacts.{u,u,u} c)
    (supply : Supply (L := L) D large r n)

def program : ResidualScan.Hard D d z L m (B*d^2) N := by
  intro K _ _ f inj Z w member ok size X _ bound τ p _ _ _
  let E := w.alignment.rowsAt
  let e := w.alignment.iso
  letI := aligned_soluble e w
  have h := chart e P size
  by_cases hit : ∃ i, primeAt (ResidualScan.restrict D f) E i = p
  · have k : p ≤ 2^(L*z) := by
      obtain ⟨i,rfl⟩ := hit
      exact prime_width P (D := ResidualScan.restrict D f) vol E i
    let y := supply f E vol (rows_le P (D := ResidualScan.restrict D f) vol E)
      (SliceLift.aligned e) h (CutRouter.present e ok) (CutRouter.model e ok) p k hit
    let T := inheritTrack base pts (f.comp Z.J.subtype)
      (inj.comp Z.J.subtype_injective) p
    exact y.1.prepared large τ ok bound (y.2.active y.1 large facts T τ bound)
  exact h.prepared large τ ok bound (h.no_rows large τ (fun i g => hit ⟨i,g.symm⟩))

end QIso.AxisProduct

