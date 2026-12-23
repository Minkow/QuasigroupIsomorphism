import Quasigroup.RowScanKeys
import Quasigroup.RowScanProjection

/-! Transport directly to a selected simple-quotient representative. Forgetting the two nested subtypes of the residual equivalence recovers the old element. In particular the executable map agrees with the structural factor projection. -/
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

variable {G : Type u} [Group G] (π : G →* W) (sur : Function.Surjective π)
  (ok : IsSolvable π.ker) {J : Finset I}
  (e : Cut.Choice (Cut.read (F.table vol room law)) J)

include vol room

theorem underlying (y : Family.large W p l) :
    forget F l (Cut.residualEquiv (F.permutation vol room) y) = y.val := by
  let b := Cut.residualEquiv (F.permutation vol room)
  obtain ⟨z,rfl⟩ := b.symm.surjective y
  change forget F l (b (b.symm z)) = _
  rw [b.apply_symm_apply]
  rfl

def through (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (i : I) :
    (Family.large W p l).comap π →* Row F l i :=
  (projection F vol room law i).comp (bring F π vol room)

include sur law in
theorem through_sur (i : I) : Function.Surjective (through F π vol room law i) :=
  (onto F vol room law i).comp (bring_sur F vol room π sur)

include e sur ok law in
theorem reads (x : (Family.large W p l).comap π) (j : J) :
    F.evalMap vol room law j ((F.liftClass vol room law e π sur ok).map x j) =
      through F π vol room law j.val x := by
  have h : Cut.residualEquiv (F.permutation vol room)
      (Cut.restrictMap π (Family.large W p l) x) = bring F π vol room x :=
    injective F l (underlying F vol room _)
  exact congrArg (projection F vol room law j.val) h
end QIso.RowScan

