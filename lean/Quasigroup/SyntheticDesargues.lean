import Quasigroup.SyntheticProject

/-! Spatial Desargues in the form needed here. The third intersection lies in both planes. Removing their distinct apexes puts it on the horizon. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}

theorem perspective (a : Ray c i i') (b : Ray c j j') (d : Ray c k k')
    (f : Par i j i' j') (g : Par i k i' k') (n : Separate c j k)
    (t : ¬P.R.Has {i.val,j.val,k.val} c) : Par j k j' k' := by
  have s := ((n.first b).second d).ne
  obtain ⟨x,m,l⟩ := cross (apart_pts n.ne) (apart_pts s)
    b.through d.through (apart_pts b.ne) (apart_pts d.ne)
  obtain ⟨p,u,v⟩ := f
  obtain ⟨q,w,y⟩ := g
  let S : Finset P.X := {i.val,p.val,q.val}
  have r : P.R.Has S x := m.join
    (u.line.join (P.R.member (by simp [S])) (P.R.member (by simp [S])))
    (w.line.join (P.R.member (by simp [S])) (P.R.member (by simp [S])))
  have r' : P.R.Has {i'.val,p.val,q.val} x := l.join
    (v.line.join (P.R.member (by simp)) (P.R.member (by simp)))
    (y.line.join (P.R.member (by simp)) (P.R.member (by simp)))
  have z : ¬P.R.Has S i'.val := by
    intro e
    apply t
    have C : P.R.Has S c := a.through.join (P.R.member (by simp [S])) e
    exact C.replace (Has3 (P.R.member (by simp))
      (On.join u (P.R.member (by simp)) (P.R.member (by simp)))
      (On.join w (P.R.member (by simp)) (P.R.member (by simp))))
  have M : On p.val q.val x := remove z r r' (P.R.spans_of_subset (subset_insert _ _))
  exact ⟨⟨x,h.proper.2.1 p.property q.property M⟩,m,l⟩

theorem noncollapse (a : Ray c i i') (b : Ray c j j') (d : Ray c k k')
    (f : Par i j i' j') (g : Par i k i' k') (n : Separate c i j)
    (r : j ≠ k) : j' ≠ k' := by
  rintro rfl
  exact r ((((n.reverse a.left).first b).second a).unique b.rev d.rev f.symm g.symm a.rev)

theorem collinear_rays (b : Ray c j j') (d : Ray c k k')
    (e : On j.val c k.val) (r : j ≠ k) (t : j' ≠ k') : Par j k j' k' := by
  obtain ⟨p,n⟩ := end_of r
  have m : On j.val k.val c := e.spin (apart_pts r)
  exact ⟨p,n,On.change n (apart_pts t) (b.on.sub on_left m) (d.on.sub on_right m)⟩

end QIso.Geometry.Synthetic

