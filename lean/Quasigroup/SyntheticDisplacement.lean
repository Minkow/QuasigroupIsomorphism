import Quasigroup.SyntheticOrbit

/-! An affine point lies on a line through another point and a point at infinity exactly when their coordinate difference is in the given direction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

namespace Vec
variable {U V W : Vec h}

theorem displace (o i j : Pt h) : act (position o j - position o i) i = j := by
  have e := step o (position o j - position o i) (position o i)
  rw [sub_add_cancel,eval_position,eval_position] at e
  exact e.symm

theorem difference (o : Pt h) : On i.val p.val j.val ↔
    Parallel p (position o j - position o i) := by
  constructor
  · intro t
    apply Parallel.from_one (i := i)
    rwa [displace]
  intro l
  have m := l i
  rwa [displace] at m

theorem parameter (o : Pt h) :
    On i.val p.val j.val ↔ ∃ A : K h, A • axis p + position o i = position o j := by
  rw [difference o,on_axis]
  exact exists_congr fun A => eq_sub_iff_add_eq

theorem radial (o : Pt h) :
    On o.val p.val j.val ↔ ∃ A : K h, A • axis p = position o j := by
  rw [parameter o,position_self]
  simp

theorem horizon_iff (i : Pt h) (p q : Dir h) : On i.val p.val q.val ↔ p = q := by
  refine ⟨fun t => by_contra fun n => At.not_on n i t,?_⟩
  rintro rfl
  exact on_right

end Vec

end QIso.Geometry.Synthetic

