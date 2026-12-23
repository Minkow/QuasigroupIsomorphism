import Quasigroup.RowScanThrough
import Quasigroup.FinestWide

/-! Install the actual output of the duplicate-removal scan. The structural proof needs only its representative property. -/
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
open Finest
variable [Finite G] (ker : π.ker = core p G)

noncomputable def rebuild (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (sur : Function.Surjective π) (ok : IsSolvable π.ker)
    (ker : π.ker = core p G) (e : Cut.Choice (Cut.read (F.table vol room law)) J) :
    QuasiCut G p d l := by
  refine {
    I := J
    Q j := F.Q j.val
    live := F.selected vol room law e
    irr j := F.irr j.val
    prim j := F.prim j.val
    pos j := F.pos j.val
    size := F.volume_chosen vol
    Y j := F.cover vol room law j.val
    quasi := F.quasisimple vol room law e
    read := F.evalMap vol room law
    onto := F.eval_onto vol room law
    central := F.eval_center vol room law
    cut := F.liftClass vol room law e π sur ok
    intrinsic := preimage l sur ker
    kernel := (F.kernel_exact vol room law e π sur ok).trans ker
    price := F.lift_cost vol room law e π sur ok
    reserve := ?_ }
  intro b
  change ((Family.large W p l).comap π).index * _ ≤ _
  rw [index_comap_of_surjective _ sur]
  exact F.reserve vol room law e b

end QIso.RowScan

