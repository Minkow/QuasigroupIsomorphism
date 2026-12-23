import Quasigroup.SparseRotationSelect

/-! An alignment permutes the occupied rotations. Their least labels coincide even when the minimizing residue is not unique. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Shifts
universe u v w t r
variable {R : Type u} [AddCommGroup R] [LinearOrder R] {Z : Type v} [LinearOrder Z]
set_option maxHeartbeats 620000

variable {W V : Bag R Z} {a b : R}

theorem least (h : Present W) (m : a ∈ support W) :
    label W (time W) ≤ label W a := by
  have v : frame W a ∈ options W := Finset.mem_image_of_mem _ m
  have e : winner (options W) ≤ frame W a := by
    rw [winner,dif_pos (show (options W).Nonempty from ⟨_,v⟩)]
    exact Finset.min'_le _ _ v
  rw [(chosen h).2] at e
  rcases Prod.Lex.le_iff.mp e with lt|eq
  · exact lt.le
  exact eq.1.le

theorem corresponding (e : rotate (counts V) b = counts W) (a : R) :
    label W a = label V (a+b) := by
  rw [same,←e,rotate_add]

theorem opposite (e : rotate (counts V) b = counts W) :
    rotate (counts W) (-b) = counts V := by
  rw [←e,rotate_add,neg_add_cancel]
  exact funext fun j => congrArg (counts V) (add_zero j)

theorem lower (p : Present W) (q : Present V) (e : rotate (counts V) b = counts W) :
    label V (time V) ≤ label W (time W) := by
  have v := corresponding e (time W)
  exact (least q ((occupied_iff v).mp (chosen p).1)).trans v.symm.le

theorem invariant (p : Present W) (q : Present V) (e : rotate (counts V) b = counts W) :
    label W (time W) = label V (time V) :=
  le_antisymm (lower q p (opposite e)) (lower p q e)

end QIso.SparseRotation

