import Quasigroup.NameLiftRows

/-! Compute both directions of the name bijection by finite lookup. Distinct rows certify uniqueness, even when the group action on positions has a kernel. -/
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

namespace Rows
variable (A : Rows I X) (B : Rows J Y) (e : X ≃ Y)
    (h : A.Preserves B e)

section
variable [Fintype J]

def seek (i : I) :=
  let img := (A.row i).image e
  (Finset.univ : Finset J).toList.find? fun j => decide (img = B.row j)

include h in
theorem found (i : I) : (A.seek B e i).isSome = true := by
  obtain ⟨j,p⟩ := h.left i
  exact List.find?_isSome.mpr ⟨j,by simp,decide_eq_true (Move.equal.mp p)⟩

def index (i : I) : J := (A.seek B e i).get (A.found B e h i)

theorem read (i : I) : Move e (A.row i) (B.row (A.index B e h i)) := by
  have eq : A.seek B e i = some (A.index B e h i) := (Option.some_get _).symm
  unfold seek at eq
  have p := List.find?_some eq
  exact Move.equal.mpr (of_decide_eq_true p)
end

variable [Fintype I] [Fintype J]

def decode : I ≃ J where
  toFun := A.index B e h
  invFun := B.index A e.symm (A.flip B e h)
  left_inv i := A.inj ((B.read A e.symm _ (A.index B e h i)).unique (A.read B e h i).symm)
  right_inv j := B.inj ((A.read B e h _).unique (B.read A e.symm (A.flip B e h) j).symm)

theorem fitted : A.Fits B e (A.decode B e h) := A.read B e h

theorem identity (i : I) (j : J) (u : Move e (A.row i) (B.row j)) :
    A.decode B e h i = j := B.inj ((A.read B e h i).unique u)

end Rows

end QIso.NameLift

