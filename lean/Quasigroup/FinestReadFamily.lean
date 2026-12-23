import Quasigroup.FinestStructure
import Quasigroup.CliffordRepresentatives

/-! Faithfulness of the representative maps is independent of the source of a flag quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing Tensor.Problem.NaturalAction

variable {d l c : ℕ}
open Cut

set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable [Finite G] {W : Type u} [Group W] [Finite W] [Fintype I]
  (F : Family.{u,u,u} W I p) (vol : ∑ i, (F.Q i).a ≤ d)
  (room : needed c d ≤ l^2) (law : PrimitiveLaw.{u,u,u} p c)
  (φ : G →* W) (onto : Function.Surjective φ) (ok : IsSolvable φ.ker) (ker : φ.ker = core p G)
  (extra : 35*d ≤ l^2) (graphs : ProjectiveLaw.{u,u,u} p)

include extra graphs in
theorem faithful_family :
    ∀ j, Function.Injective ((from_family F vol room law φ onto ok ker).read j) :=
  fun j => (F.bijective vol room law extra graphs (F.ready vol room law).choose_spec j).1

end QIso.Finest

