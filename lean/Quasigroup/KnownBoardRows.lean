import Quasigroup.KnownBoardVolume
import Quasigroup.CarryCover
import Quasigroup.ResidualScanKernel

/-! Keep the matrix kernel of the actual joint group, including all nontrivial point actions that the matrix coordinates do not see. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
variable (D : Cover G (space l).T)

open PrimeCuts

def matrices := (rowMap l).comp D.matrices

def rows : ShearPlan.Keys (axes l) → Input D.joint :=
  ResidualScan.restrict (ShearPlan.inputs (axes l)) (matrices D)

theorem separate : Function.Injective (fun j => (rows D j).p) :=
  ShearPlan.separated (axes l)

theorem population : PrimeCuts.volume (rows D) = Carry.orders l :=
  (ShearPlan.volume_eq (axes l)).trans (volume l)

theorem kernel : start (rows D) = D.matrices.ker := by
  rw [rows,ResidualScan.kernel,ShearPlan.trivial]
  ext g
  rw [Subgroup.mem_comap,Subgroup.mem_bot,MonoidHom.mem_ker]
  change rowMap l (D.matrices g) = 1 ↔ _
  rw [←map_one (rowMap l),(faithful l).eq_iff]

variable (J : Subgroup D.joint)

def inside := ResidualScan.restrict (rows D) J.subtype

theorem inside_separate : Function.Injective (fun j => (inside D J j).p) :=
  separate D

theorem inside_volume : PrimeCuts.volume (inside D J) = Carry.orders l :=
  population D

theorem remaining : start (inside D J) = D.matrices.ker.subgroupOf J := by
  rw [inside,ResidualScan.kernel,kernel]
  rfl

theorem soluble (sol : IsSolvable (D.matrices.ker ⊓ J : Subgroup D.joint)) :
    IsSolvable (start (inside D J)) := by
  rw [remaining]
  let f : D.matrices.ker.subgroupOf J →* (D.matrices.ker ⊓ J : Subgroup D.joint) :=
    (J.subtype.comp (D.matrices.ker.subgroupOf J).subtype).codRestrict _
      (fun x => ⟨x.property,x.val.property⟩)
  exact solvable_of_solvable_injective (f := f)
    (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun t : (D.matrices.ker ⊓ J : Subgroup D.joint) => t.val) h)))

end QIso.KnownBoard

