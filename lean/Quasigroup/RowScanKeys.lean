import Quasigroup.RowScanSource
import Quasigroup.IsolationTour

/-! Send the computed generators of the first domain into the residual on the permutation kernel. The resulting list surjects in the subgroup sense and does not grow. -/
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

variable {G : Type u} [Group G] (π : G →* W) (onto : Function.Surjective π)
    (L : List G) (gen : groupOf L = (Family.large W p l).comap π)
include vol room

include onto in
theorem bring_sur : Function.Surjective (bring F π vol room) := by
  intro y
  obtain ⟨x,h⟩ := onto (forget F l y)
  have k : π x ∈ Family.large W p l := by
    rw [←view F vol room,h]
    exact ⟨y,rfl⟩
  exact ⟨⟨x,k⟩,injective F l h⟩

def keys (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (L : List G) (gen : groupOf L = (Family.large W p l).comap π) : List (Source F l) :=
  (Isolation.asKeys gen).map (bring F π vol room)

include gen onto in
theorem keys_all : groupOf (keys F π vol room L gen) = ⊤ := by
  rw [keys,Sims.project,Isolation.all_keys gen,
    map_top_of_surjective _ (bring_sur F vol room π onto)]

include gen in
theorem length : (keys F π vol room L gen).length = L.length := by
  simp [keys,Isolation.asKeys]
end QIso.RowScan

