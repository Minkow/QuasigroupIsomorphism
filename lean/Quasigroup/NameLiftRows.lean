import Quasigroup.NameLiftPath

/-! A row index is determined by its subset. Recover the index of an image by looking up the matching subset in the given finite list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameLift
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard
universe u v w t
variable {G : Type u} [Group G] {I J X Y Z W : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 320000

structure Rows (I X : Type u) where
  row : I → Finset X
  inj : Function.Injective row

def Move (e : X ≃ Y) (x : Finset X) (y : Finset Y) :=
  ∀ z, z ∈ x ↔ e z ∈ y

namespace Move
variable {e : X ≃ Y} {x : Finset X} {y : Finset Y}

theorem symm (h : Move e x y) : Move e.symm y x :=
  fun z => by simpa only [apply_symm_apply] using (h (e.symm z)).symm

theorem trans {f : Y ≃ Z} {z : Finset Z} (h : Move e x y) (p : Move f y z) :
    Move (e.trans f) x z := fun t => (h t).trans (p (e t))

theorem unique {z : Finset Y} (u : Move e x y) (v : Move e x z) : y = z := by
  ext t
  obtain ⟨s,rfl⟩ := e.surjective t
  exact (u s).symm.trans (v s)

theorem equal [DecidableEq Y] : Move e x y ↔ x.image e = y := by
  constructor
  · intro u
    ext t
    obtain ⟨s,rfl⟩ := e.surjective t
    simpa only [Finset.mem_image,e.injective.eq_iff,exists_eq_right] using u s
  rintro rfl z
  simp only [Finset.mem_image,e.injective.eq_iff,exists_eq_right]

end Move

namespace Rows
variable (A : Rows I X) (B : Rows J Y) (e : X ≃ Y)

structure Preserves : Prop where
  left : ∀ i, ∃ j, Move e (A.row i) (B.row j)
  right : ∀ j, ∃ i, Move e (A.row i) (B.row j)

def Fits (d : I ≃ J) := ∀ i, Move e (A.row i) (B.row (d i))

theorem fits {d : I ≃ J} (h : A.Fits B e d) : A.Preserves B e :=
  ⟨fun i => ⟨_,h i⟩,fun j => ⟨d.symm j,by simpa only [apply_symm_apply] using h (d.symm j)⟩⟩

theorem flip (h : A.Preserves B e) : B.Preserves A e.symm :=
  ⟨fun j => (h.right j).imp fun _ p => p.symm,fun i => (h.left i).imp fun _ p => p.symm⟩

end Rows

end QIso.NameLift

