import Quasigroup.ResidualScanKernel
import Quasigroup.KernelScanAlign

/-! What the residual cut actually guarantees. The projection has soluble kernel and its true image is aligned with the new high-rank factors. The index controls subsequent restrictions. -/
set_option autoImplicit false
namespace QIso.ResidualScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts
universe u v
variable {G J : Type u} [Group G] [Group J] {I : Type u}
    (D : I → Input G) (f : J →* G)
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 950000

open Isolation QuotientScan
variable {c d z L B M : ℕ} [Finite G] [Fintype I]
set_option maxHeartbeats 1480000

omit [Finite G] in
theorem transfer {K R : Subgroup G} (e : K = R)
    (U : Subgroup K) (V : Subgroup R) (eq : U.map K.subtype = V.map R.subtype)
    (sol : IsSolvable V) : IsSolvable U := by
  subst R
  rwa [Subgroup.map_injective K.subtype_injective eq]

structure Separated (D : I → Input G) (Z : QuotientScan.Result G) (d z L : ℕ) : Prop where
  complete : Complete Z.J Z.J.index Z.lists
  index : Z.J.index ≤ 2^(2*L*d^2/z)
  points : Z.data.points.length ≤ L*d
  degree : Nat.card Z.data.X ≤ 2^(L*d)
  soluble : IsSolvable Z.data.view.ker
  model : ∃ E : ∀ i, (D i).Answer (rankCut d z),
    ∃ v : Z.J = Isolation.joint (projections D E),
      ∃ e : Z.data.view.range ≃* (∀ i : PrimeCuts.rows D E, component D E i.1 i.2),
        ∀ x : Z.J, e (Z.data.view.rangeRestrict x) =
          PrimeCuts.map D E (inclusion v.le x)

end QIso.ResidualScan

