import Quasigroup.SyntheticDisplacement

/-! Recover lines lying entirely at infinity by projection from the origin. The intermediate affine point resolves the two summands. -/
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

variable {r₀ : Dir h}

theorem two_lines (n : p ≠ q) (a : P.R.Has S i.val) (b : P.R.Has S p.val)
    (c : P.R.Has S j.val) (d : P.R.Has S q.val) (s : P.R.r S ≤ 3) :
    ∃ k : Pt h, On i.val p.val k.val ∧ On j.val q.val k.val := by
  obtain ⟨x,u,v⟩ := in_plane (distinguished i p) (distinguished j q) s a b c d
  have m : x ∉ h.H := by
    intro w
    let r : Dir h := ⟨x,w⟩
    exact n (((horizon_iff i p r).mp u).trans ((horizon_iff j q r).mp v).symm)
  exact ⟨⟨x,m⟩,u,v⟩

theorem ideal_only (n : p ≠ q) (t : P.R.Has {p.val,q.val,i.val} r₀.val) :
    On p.val q.val r₀.val := by
  obtain ⟨x,y,z⟩ := meet (mt Subtype.ext n) (distinguished i r₀) t
  let s : Dir h := ⟨x,h.proper.2.1 p.property q.property y⟩
  have e := (horizon_iff i r₀ s).mp z
  exact e.symm ▸ (show On p.val q.val s.val from y)

theorem lift_axis (o : Pt h) (p : Dir h) : On o.val p.val (evalAt o (axis p)).val :=
  (radial o).mpr ⟨1,by rw [one_smul,position_eval]⟩

theorem ideal_sum (o : Pt h) (n : p ≠ q) :
    On p.val q.val r₀.val ↔ ∃ A B : K h, A • axis p + B • axis q = axis r₀ := by
  let j := evalAt o (axis r₀)
  have u : On o.val r₀.val j.val := lift_axis o r₀
  have e : position o j = axis r₀ := position_eval o _
  have z : o ≠ j := by
    intro t
    rw [← t,position_self] at e
    exact axis_ne _ e.symm
  let S : Finset P.X := {p.val,q.val,o.val}
  have a : P.R.Has S p.val := P.R.member (by simp [S])
  have b : P.R.Has S q.val := P.R.member (by simp [S])
  have y : P.R.Has S o.val := P.R.member (by simp [S])
  constructor
  · intro f
    have d := u.join y (f.join a b)
    obtain ⟨k,g,w⟩ := two_lines n d a y b (cap3 _ _ _)
    obtain ⟨B,v⟩ := (radial o).mp w
    obtain ⟨A,s⟩ := (parameter o).mp (g.turn (distinguished k p).symm)
    exact ⟨A,B,by rw [v,s,e]⟩
  rintro ⟨A,B,w⟩
  let k := evalAt o (B • axis q)
  have v : B • axis q = position o k := (position_eval o _).symm
  have f : On o.val q.val k.val := (radial o).mpr ⟨B,v⟩
  have g : On k.val p.val j.val := (parameter o).mpr ⟨A,by rw [← v,w,e]⟩
  exact ideal_only n ((u.spin (apart_pts z)).join y (g.join (f.join y b) a))

end Vec

end QIso.Geometry.Synthetic

