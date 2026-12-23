import Quasigroup.CliffordCompare
import Quasigroup.CutScan
import Quasigroup.FlagScanEntry

/-! The residual inside the permutation kernel is a subtype of the full joint action. Lift an element into this subtype by its original value, without a choice of coset representatives. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    {p d l c : ℕ} [Fact p.Prime] (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 870000

abbrev Source (l : ℕ) := F.source (p := p) (l := l)
def forget (l : ℕ) : Source F l →* W :=
  F.act.ker.subtype.comp (Source F l).subtype

omit [Finite W] [Fintype I] in
theorem injective (l : ℕ) : Function.Injective (forget F l) :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

include vol room in
theorem view : (forget F l).range = Family.large W p l := by
  rw [Family.large,Cut.project_kernel (F.permutation vol room)]
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  · rintro ⟨x,m,rfl⟩
    exact ⟨⟨x,m⟩,rfl⟩

def put (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (w : W) (h : w ∈ Family.large W p l) : Source F l := by
  rw [Family.large,Cut.project_kernel (F.permutation vol room)] at h
  have k : w ∈ F.act.ker := map_subtype_le _ h
  refine ⟨⟨w,k⟩,?_⟩
  obtain ⟨y,b,rfl⟩ := h
  exact b

def bring {G : Type u} [Group G] (π : G →* W)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2) :
    (Family.large W p l).comap π →* Source F l where
  toFun x := put F vol room (π x.val) x.property
  map_one' := injective F l (map_one π)
  map_mul' x y := injective F l (map_mul π x.val y.val)
end QIso.RowScan

