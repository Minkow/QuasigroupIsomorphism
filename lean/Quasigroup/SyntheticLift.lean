import Quasigroup.SyntheticDesargues

/-! Move the comparison point out of the plane for the planar case. When the two rays coincide, use the common direction and noncollapse directly. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}

theorem skew (u : ¬ P.R.Has S i.val) (t : P.R.Has S c) (z : P.R.Has S j.val)
    (w : P.R.Has S k.val) (n : Separate c j k) (b : j.val ≠ c) :
    ¬P.R.Has {i.val,j.val,k.val} c := by
  intro a
  exact n.misses b (remove u t a (by simpa [Spans] using And.intro z w))

theorem tip (u : ¬P.R.Has S i.val) (t : P.R.Has S c) (z : P.R.Has S j.val) :
    Separate c j i := fun a => u (a.join z t)

theorem desargues (a : Ray c i i') (b : Ray c j j') (d : Ray c k k')
    (f : Par i j i' j') (g : Par i k i' k') (m : Separate c i j)
    (w : Separate c i k) (r : j ≠ k) : Par j k j' k' := by
  by_cases n : On j.val c k.val
  · exact collinear_rays b d n r (noncollapse a b d f g m r)
  by_cases e : P.R.Has {i.val,j.val,k.val} c
  · obtain ⟨l,t⟩ := away h (cap3 i.val j.val k.val)
    have x : P.R.Has {i.val,j.val,k.val} i.val := P.R.member (by simp)
    have y : P.R.Has {i.val,j.val,k.val} j.val := P.R.member (by simp)
    have z : P.R.Has {i.val,j.val,k.val} k.val := P.R.member (by simp)
    obtain ⟨l',q,u⟩ := a.project (tip t e x)
    have L := perspective a b q f u (tip t e y) (by
      rw [pair_comm j.val l.val,insert_comm i.val l.val]
      exact skew t e x y m a.left)
    have R := perspective a d q g u (tip t e z) (by
      rw [pair_comm k.val l.val,insert_comm i.val l.val]
      exact skew t e x z w a.left)
    exact perspective q b d L.rev R.rev n (skew t e y z n b.left)
  exact perspective a b d f g n e

end QIso.Geometry.Synthetic

