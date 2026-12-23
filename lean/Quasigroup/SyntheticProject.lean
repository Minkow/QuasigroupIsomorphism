import Quasigroup.SyntheticRay

/-! The intersection of the radial line and the parallel through the image of the base point. The new point is affine and different from the center. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}

namespace Ray

theorem project (u : Ray c i i') (n : Separate c i j) :
    ∃ j', Ray c j j' ∧ Par i j i' j' := by
  obtain ⟨p,d⟩ := end_of n.ne
  have e : ¬On i.val c p.val := fun t => n (d.line.sub on_left t)
  have a : ¬On j.val c p.val := fun t => n.reverse u.left (d.swap.line.sub on_left t)
  have b : ¬On i'.val p.val c := fun t => e (u.same.mpr (t.spin u.right))
  have f : ¬On i'.val p.val j.val := by
    intro t
    have m : On j.val p.val i'.val := t.turn (distinguished j p).symm
    have g : On i.val p.val i'.val := m.sub d.line on_right
    exact e ((u.axis).mpr (g.spin (apart_pts u.ne)))
  have L : P.R.Has {j.val,c,i'.val} p.val := On.join d
    (u.rev.into (P.R.member (by simp)) (P.R.member (by simp)))
    (P.R.member (by simp))
  obtain ⟨x,y,z⟩ := meet n.out (distinguished i' p) L
  have m : p.val ≠ x := by intro l; exact a (l.symm ▸ y)
  have t : x ∉ h.H := outside _ i'.property _ p.property z m
  let k : Pt h := ⟨x,t⟩
  have jk : j ≠ k := fun e => f (e.symm ▸ (show On i'.val p.val k.val from z))
  have ik : i' ≠ k := by
    intro g
    apply (n.first u).reverse u.right
    rw [g]
    exact y
  exact ⟨k,⟨n.out,fun l => b ((show x = c from l) ▸ z),jk,y.spin (apart_pts jk)⟩,
    p,d,dir_at z ik⟩

end Ray

end QIso.Geometry.Synthetic

