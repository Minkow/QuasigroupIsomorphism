import Quasigroup.SyntheticIncidence

/-! Rank operations needed on triples. No rank assumption on the complement of an affine patch. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}

theorem cap3 (x y z : P.X) : P.R.r {x,y,z} ≤ 3 :=
  (P.R.cap _).trans card_le_three

theorem in_plane (n : a ≠ b) (m : c ≠ d) (k : P.R.r S ≤ 3)
    (i : P.R.Has S a) (j : P.R.Has S b) (r : P.R.Has S c) (s : P.R.Has S d) :
    ∃ e, On a b e ∧ On c d e :=
  plane n m (le_trans (Spans.bound (S := S) (by
    simpa [Spans] using And.intro i (And.intro j (And.intro r s)))) k)

theorem meet (n : a ≠ b) (m : c ≠ d) (i : P.R.Has {a,b,c} d) :
    ∃ e, On a b e ∧ On c d e :=
  in_plane n m (cap3 a b c) (P.R.member (by simp)) (P.R.member (by simp))
    (P.R.member (by simp)) i

theorem cross (n : a ≠ b) (m : c ≠ d) (i : On a c e) (j : On b d e)
    (r : a ≠ c) (s : b ≠ d) :
    ∃ z, On a b z ∧ On c d z :=
  plane n m (through (apart r) (apart s) (live _) i j)

theorem avoid (n : P.R.r S ≤ 3) : ∃ a, ¬ P.R.Has S a := by
  by_contra! all
  have u : P.R.Spans S univ := fun x _ => all x
  exact (show P.R.r univ ≤ 3 from u.bound.trans n).not_gt P.law.dimension

theorem remove (h : ¬ P.R.Has S a) (k : P.R.Has S e)
    (j : P.R.Has (insert a T) e) (t : P.R.Spans S T) :
    P.R.Has T e := (clear h t k).mp j

theorem Has3 (h : P.R.Has S a) (j : P.R.Has S b) (k : P.R.Has S c) :
    P.R.Spans S {a,b,c} := by simpa [Spans] using And.intro h (And.intro j k)

end QIso.Geometry.Synthetic

