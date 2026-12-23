import Quasigroup.JointRename
import Quasigroup.OriginalRank

/-! Distinct choices of representatives may occur before and after
renaming. Only their parallel classes must agree. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Rename
open Finset Code
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {R : Rank X} {N : Rank Y} (u : R.Rename N) {h r n : ℕ}

def sets : Set X ≃ Set Y where
  toFun A := u.e '' A
  invFun A := u.e.symm '' A
  left_inv := u.e.symm_image_image
  right_inv := u.e.image_symm_image

def dot (a : R.Dot) : N.Dot :=
  ⟨u.sets a.val,u.e a.repr,(u.live _).mp a.live,by
    change N.direction ∅ (u.e a.repr) = u.e '' a.val
    rw [← u.origin,a.exact_label]⟩

def dots : R.Dot ≃ N.Dot where
  toFun := u.dot
  invFun := u.symm.dot
  left_inv a := Dot.ext (u.sets.symm_apply_apply a.val)
  right_inv a := Dot.ext (u.sets.apply_symm_apply a.val)

theorem dots_val (a : R.Dot) : (u.dots a).val = u.sets a.val := rfl

theorem repr (a : R.Dot) : N.Link ∅ (u.e a.repr) (u.dots a).repr := by
  apply direction_iff.mp
  rw [← u.origin,a.exact_label,Dot.exact_label]
  rfl

def simple : R.simpleRank.Rename N.simpleRank where
  e := u.dots
  rank S := by
    have e := Link.images (S := ∅) (I := S) (f := u.e ∘ Dot.repr) (g := Dot.repr ∘ u.dots)
      (fun a _ => u.repr a)
    simp only [cut_empty] at e
    unfold simpleRank pull
    dsimp
    rw [u.rank,image_image,image_image]
    exact e

variable [Fintype X] [Fintype Y] (D : R.Scene h r n) (E : N.Scene h r n)

theorem active_eq : R.active.image u.e = N.active := by
  ext y
  obtain ⟨x,rfl⟩ := u.e.surjective y
  simp [active,u.live]

abbrev jointMap := u.joint D.supply E.supply
abbrev pointMap := (u.jointMap D E).simple

theorem labels (x : X) :
    (u.jointMap D E).sets (D.label x) = E.label (u.e x) := by
  change (u.jointMap D E).e '' D.joint.direction ∅ (D.point x) =
    E.joint.direction ∅ (E.point (u.e x))
  rw [(u.jointMap D E).origin]
  exact congrArg (E.joint.direction ∅) (u.point _ _ _)

theorem originals : D.originalsSet.image (u.jointMap D E).sets = E.originalsSet := by
  rw [Scene.originalsSet,Scene.originalsSet,← u.active_eq,image_image,image_image]
  exact congrArg (fun f => R.active.image f) (funext (u.labels D E))

theorem roots : D.roots.image (u.pointMap D E).e = E.roots := by
  apply image_injective Dot.val_inj
  rw [E.roots_image,← u.originals D E,← D.roots_image,image_image,image_image]
  rfl

end QIso.Geometry.Rank.Rename
