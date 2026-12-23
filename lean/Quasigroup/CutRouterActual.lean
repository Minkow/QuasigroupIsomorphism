import Quasigroup.CutRouterPreimage
import Quasigroup.SliceLiftAligned

/-! The small action already present after separation supplies both the equality test and the coordinates for lifting. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open SliceLift
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v
variable {G : Type u} [Group G] {I : Type u} [Fintype I] {D : I → Input G}
    {c d z L B m N : ℕ} {Z : QuotientScan.Result G}
    {E : ∀ i, (D i).Answer (rankCut d z)}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1860000
variable (e : Z.data.view.range ≃* (∀ i : rows D E, component D E i.1 i.2))
    {member : Z.J → List Z.J → Bool} (ok : ∀ g R, member g R = true ↔ g ∈ groupOf R)

def present : Presentation (aligned e) where
  data := Z.data
  same := by
    intro x y
    change _ ↔ e (Z.data.view.rangeRestrict x) = e (Z.data.view.rangeRestrict y)
    rw [e.injective.eq_iff]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  seeds := internal Z.lists.2
  full := internal_all _
  member := member
  exact := ok

def model : (present e ok).Model where
  write := Z.data.view.range.subtype.comp e.symm.toMonoidHom
  compatible := by
    intro x
    change (e.symm (e (Z.data.view.rangeRestrict x))).val = _
    rw [e.symm_apply_apply]
    rfl

end QIso.CutRouter

