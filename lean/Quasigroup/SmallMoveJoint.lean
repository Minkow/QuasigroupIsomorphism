import Quasigroup.CliffordExact
import Quasigroup.CutPrice
import Quasigroup.SmallMoveLocal

/-! An ambient subgroup characterized by the block permutation and the local residuals. One derived step recovers the intrinsic residual, including repeated factors. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
  Short Cut
universe u v w t
variable {W : Type v} [Group W] {I : Type t} {p d l c : ℕ} [Fact p.Prime]
    (F : Family.{u,v,t} W I p)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

noncomputable def bridge (l : ℕ) : Subgroup W :=
  (⨅ i, (retained (F.Q i) (p^(l^2))).comap (F.each i)).map F.act.ker.subtype

theorem bridge_mem (l : ℕ) (x : W) :
    x ∈ bridge F l ↔ ∃ h : x ∈ F.act.ker, ∀ i,
      F.each i ⟨x,h⟩ ∈ retained (F.Q i) (p^(l^2)) := by
  constructor
  · rintro ⟨y,k,rfl⟩
    exact ⟨y.property,mem_iInf.mp k⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨x,h⟩,mem_iInf.mpr k,rfl⟩

variable [Finite W] [Fintype I]
    (vol : ∑ i, (F.Q i).a ≤ d)
    (room : needed c d ≤ l^2) (law : PrimitiveLaw.{u,v,v} p c)
include vol room law

theorem bridge_derived : ⁅bridge F l,bridge F l⁆ = Family.large W p l := by
  rw [Family.large,project_kernel (F.permutation vol room),joint_derived _
    (F.separates vol room law),map_commutator]
  rfl

theorem bridge_price :
    ⁅bridge F l,bridge F l⁆.index ≤ p^((costLog d+(l+6))*d) := by
  rw [bridge_derived F vol room law]
  exact F.price_exact vol room law

end QIso.SmallMove

