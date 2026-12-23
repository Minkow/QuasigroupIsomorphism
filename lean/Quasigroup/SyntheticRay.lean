import Quasigroup.SyntheticDirection

/-! Moving a point on its line through a center, finite or ideal. Nontrivial moves on different rays have distinct images. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}

structure Ray (c : P.X) (i i' : Pt h) : Prop where
  left : i.val ≠ c
  right : i'.val ≠ c
  ne : i ≠ i'
  through : On i.val i'.val c

def Separate (c : P.X) (i j : Pt h) := ¬On i.val c j.val

namespace Ray
variable (a : Ray c i i')

theorem rev (a : Ray c i i') : Ray c i' i :=
  ⟨a.right,a.left,a.ne.symm,a.through.swap⟩

theorem on (a : Ray c i i') : On i.val c i'.val :=
  a.through.spin a.left

theorem into (a : Ray c i i') (e : P.R.Has S i.val) (u : P.R.Has S c) :
    P.R.Has S i'.val :=
  a.on.join e u

theorem same (a : Ray c i i') : On i.val c x ↔ On i'.val c x :=
  ⟨fun t => t.sub a.rev.on on_right,fun t => t.sub a.on on_right⟩

theorem axis (a : Ray c i i') : On i.val c x ↔ On i.val i'.val x :=
  ⟨fun t => t.sub on_left a.through,fun t => t.sub on_left a.on⟩

end Ray

namespace Separate

theorem ne (n : Separate c i j) : i ≠ j := by
  rintro rfl
  exact n on_left

theorem out (n : Separate c i j) : j.val ≠ c := by
  intro e
  exact n (by rw [e]; exact on_right)

theorem reverse (n : Separate c i j) (e : i.val ≠ c) : Separate c j i :=
  fun u => n (u.turn e.symm)

theorem misses (n : Separate c i j) (e : i.val ≠ c) : ¬On i.val j.val c :=
  fun u => n (u.spin e)

theorem first (n : Separate c i j) (t : Ray c i i') : Separate c i' j :=
  mt t.same.mpr n

theorem second (n : Separate c i j) (t : Ray c j j') : Separate c i j' :=
  fun w => n (t.rev.on.sub w on_right)

theorem unique (n : Separate c i j) (a : Ray c i i') (b : Ray c i k)
    (f : Par j i j' i') (g : Par j i j' k) (d : Ray c j j') : i' = k := by
  have t := (f.symm.trans g).line
  exact Subtype.ext (unique_meet (n.second d) a.on b.on on_right t)

end Separate

theorem ray_of_at (p : Dir h) (t : At i j p) : Ray p.val i j :=
  ⟨distinguished i p,distinguished j p,t.ne,t⟩

end QIso.Geometry.Synthetic

