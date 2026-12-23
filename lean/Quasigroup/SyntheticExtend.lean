import Quasigroup.SyntheticLift

/-! Extend the projection to the base line using any auxiliary off-line projection. Compare two such auxiliary projections through a third ray if necessary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}

structure Good (c : P.X) (i i' j j' : Pt h) : Prop where
  ray : Ray c j j'
  off : Separate c i j → Par i j i' j'
  comp : ∀ ⦃k k' : Pt h⦄, Separate c i k → Ray c k k' → Par i k i' k' →
    k ≠ j → Par k j k' j'

theorem swap_base (e : On i.val c j.val) (w : Separate c i k) (o : j.val ≠ c) :
    Separate c k j :=
  fun v => w ((v.turn o.symm).sub e on_right)

theorem Good.initial (a : Ray c i i') : Good c i i' i i' :=
  ⟨a,fun t => (t on_left).elim,fun _ _ _ _ g _ => g.rev⟩

theorem compare (a : Ray c i i') (b : Ray c j j') (d : Ray c k k')
    (r : Ray c l l') (m : Separate c i k) (u : Separate c i l)
    (n : On i.val c j.val) (w : Separate c k l)
    (f : Par i k i' k') (g : Par k j k' j') (v : Par i l i' l') :
    Par l j l' j' := by
  have y := desargues a d r f v m u w.ne
  exact desargues d r b y g w (swap_base n m b.left) (swap_base n u b.left).ne

theorem extend (a : Ray c i i') (e : j.val ≠ c) : ∃ j', Good c i i' j j' := by
  by_cases n : On i.val c j.val
  · obtain ⟨k,m⟩ := off_line i c
    obtain ⟨k',d,f⟩ := a.project m
    obtain ⟨j',b,g⟩ := d.project (swap_base n m e)
    refine ⟨j',b,fun t => (t n).elim,?_⟩
    intro l l' u r v _
    by_cases w : On k.val c l.val
    · obtain ⟨o,z⟩ := away h (cap3 i.val c k.val)
      have x : P.R.Has {i.val,c,k.val} c := P.R.member (by simp)
      have y : P.R.Has {i.val,c,k.val} k.val := P.R.member (by simp)
      have t : Separate c i o := tip z x (P.R.member (by simp))
      obtain ⟨o',q,L⟩ := a.project t
      have E := compare a b d q m t n (tip z x y) f g L
      have N : Separate c l o := tip z x (w.join y x)
      exact compare a b q r t u n (N.reverse r.left) L E v
    exact compare a b d r m u n w f g v
  obtain ⟨j',b,g⟩ := a.project n
  exact ⟨j',b,fun _ => g,fun _ _ t d f => desargues a d b f g t n⟩

end QIso.Geometry.Synthetic

