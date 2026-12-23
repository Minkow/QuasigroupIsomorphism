import Quasigroup.LinearGenerators
import Quasigroup.CarryMatrix
import Quasigroup.InsideList
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! A generating list for the full group on one prime axis. It is formed by two explicit lists and small determinant tests. No enumeration of all matrices is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
variable {ε : ℝ}
variable (a : Axis.{u})
set_option maxHeartbeats 2500000

open Matrix StarBlocks.Linear

def invertible (M : a.Ring) : a.Ringˣ :=
  if h : M.det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero M h else 1

theorem retain (M : a.Ringˣ) : invertible a M.val = M := by
  rw [invertible,dif_pos (isUnits_det_units M).ne_zero]
  exact Units.ext rfl

def diagonalList : List a.Ringˣ :=
  (Finset.univ.toList (α := Fin a.dim → ZMod a.p)).map fun x =>
    invertible a (diagonal x)

def shearList : List a.Ringˣ :=
  (Finset.univ.toList (α := (Fin a.dim × Fin a.dim) × ZMod a.p)).map fun x =>
    invertible a (transvection x.1.1 x.1.2 x.2)

def matrices := diagonalList a ++ shearList a

theorem all_matrices : groupOf (matrices a) = ⊤ := by
  apply top_unique
  rw [← StarBlocks.Linear.all (ZMod a.p) a.dim]
  apply Subgroup.closure_mono
  rintro g (⟨x,e⟩ | ⟨t,e⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,by simp,by rw [← e,retain]⟩)
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨((t.i,t.j),t.c),by simp,by change invertible a t.toMatrix = g; rw [← e,retain]⟩)

theorem size : (matrices a).length = Nat.card a.V + a.dim * a.dim * a.p := by
  simp [matrices,diagonalList,shearList,a.size,ZMod.card]

end QIso.AxisLift

