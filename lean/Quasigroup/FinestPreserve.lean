import Quasigroup.FinestReading
import Quasigroup.CutFaithful

/-! The core survives the removal of every low-rank factor provided that the representative maps are faithful. The restriction is a preimage, even in the absence of any splitting. -/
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
namespace QuasiCut
variable (A : QuasiCut G p d l)

variable (faith : ∀ i, Function.Injective (A.read i))
include faith

theorem first : Function.Injective (Cut.Section.family A.row).map := by
  apply Cut.Section.family_injective
  intro i x y h
  exact Subtype.ext (faith i h)

theorem second (room : needed c d ≤ l^2) :
    (A.large room).map.ker.map (A.large room).domain.subtype = core p G := by
  rw [large,Cut.Section.preserve _ _ (Cut.Section.keep_full _ _).1,
    all,Cut.Section.preserve _ _ (A.first faith),A.kernel]

theorem more [Finite G] (room : needed c d ≤ l^2)
    {Y : (A.toMatrix room).I → Type u} [∀ i, Group (Y i)]
    (U : ∀ i, Cut.Section ((A.toMatrix room).R i) (Y i))
    (mono : ∀ i, Function.Injective (U i).map) :
    ((A.toMatrix room).trim U).map.ker.map ((A.toMatrix room).trim U).domain.subtype =
      core p G := by
  rw [MatrixCut.trim,Cut.Section.preserve _ _ (Cut.Section.family_injective U mono)]
  exact A.second faith room

end QuasiCut

end QIso.Finest

