import Quasigroup.ResidualScanSeparated

/-! Keep the chosen comparison coordinates as data. Existence of aligned coordinates is used here, before constructing any prepared solver. -/
set_option autoImplicit false
namespace QIso.ResidualScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts
universe u v
variable {G J : Type u} [Group G] [Group J] {I : Type u}
    {D : I → Input G} {Z : QuotientScan.Result G}
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 950000

open Isolation QuotientScan
variable {c d z L B M : ℕ} [Finite G] [Fintype I]
set_option maxHeartbeats 1480000


structure Alignment (D : I → Input G) (Z : QuotientScan.Result G) (d z : ℕ) where
  rowsAt : ∀ i, (D i).Answer (rankCut d z)
  eq : Z.J = Isolation.joint (projections D rowsAt)
  iso : Z.data.view.range ≃*
    (∀ i : PrimeCuts.rows D rowsAt, component D rowsAt i.1 i.2)
  law : ∀ x : Z.J, iso (Z.data.view.rangeRestrict x) =
    PrimeCuts.map D rowsAt (inclusion eq.le x)

noncomputable def Separated.alignment (w : Separated D Z d z L) : Alignment D Z d z :=
  Classical.choice <| by
    obtain ⟨E,h,e,k⟩ := w.model
    exact ⟨E,h,e,k⟩

end QIso.ResidualScan

