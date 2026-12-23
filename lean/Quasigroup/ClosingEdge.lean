import Quasigroup.WalkTest

/-! A zero letter closes a path. The two orientations of a closing
edge span one another. A singleton path may itself be the reverse edge. -/
set_option autoImplicit false
namespace QIso.Geometry
open Finset Term Walk
universe u
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]
    {P : Atlas A} {S : Finset A} {l k : List (A × A)} {a b v w : A} {s : ℕ}

namespace Atlas

theorem reverse_has (P : Atlas A) (a b : A) : P.R.Has {edge b a 0} (edge a b 0) := by
  let C := P.get _ (five a b 0 0 0)
  apply C.span _ _ (by simp [Uses]) (by simp [Uses])
  intro M h
  have e : value C.f (edge a b 0) = -value C.f (edge b a 0) := by
    simp [value,C.zero]
  rw [e]
  exact M.neg_mem (h _ (mem_singleton_self _))

theorem reverse_edge (P : Atlas A) (a b : A) (D : Finset (Term A)) :
    P.R.r (insert (edge a b 0) D) = P.R.r (insert (edge b a 0) D) := by
  simpa using Rank.Has.alternate (S := ∅) (P.reverse_has a b) (P.reverse_has b a) D

theorem extra_zero {L : List A} (h : P.points.Adds S L) :
    P.points.Adds (insert 0 S) L := by
  unfold Rank.Adds at *
  rw [union_insert,P.zero_has,P.zero_has]
  exact h

end Atlas

namespace Walk

theorem Good.left (g : Good P (l ++ k)) :
    P.points.Adds ((verts k).toFinset ∪ (letters (l ++ k)).toFinset) (verts l) := by
  rw [Good,verts_append,Rank.adds_append] at g
  exact g.2

theorem Good.left_good (g : Good P (l ++ k)) : Good P l := by
  apply g.left.weaken
  rw [letters_append,List.toFinset_append]
  exact subset_union_left.trans subset_union_right

theorem Good.initial (g : Good P (l ++ (b,w)::k)) :
    Good P (l ++ [(b,0)]) := by
  simp only [Good,verts_append,verts_cons,letters_append,letters_cons,List.toFinset_append,
    List.toFinset_cons,verts_nil,letters_nil,List.toFinset_nil,union_insert,union_empty] at g ⊢
  rw [show b :: verts k = [b] ++ verts k from rfl,← List.append_assoc (verts l) [b] (verts k)] at g
  exact Atlas.extra_zero (P := P) (g.prefix.weaken
    ((show (letters l).toFinset ⊆ (letters l).toFinset ∪ (letters k).toFinset from
      subset_union_left).trans (subset_insert _ _)))

omit [InvolutiveNeg A] in
theorem cycle_close (l : List (A × A)) (a b v : A) :
    cycle (((a,v)::l) ++ [(b,0)]) = insert (edge b a 0) (walk ((a,v)::l) b) := by
  rw [cycle_rot]
  rfl

theorem close_test (room : P.Room s) (fit : ((a,v)::l).length ≤ 100*s)
    (g : Good P (((a,v)::l) ++ (b,w)::k)) :
    P.Z (word ((a,v)::l)) ↔
      P.R.r (insert (edge b a 0) (walk ((a,v)::l) b)) < ((a,v)::l).length + 1 := by
  rw [Atlas.test_at room fit g.left_good,← add_zero (by simp) g.initial,Dep,cycle_close]
  simp

theorem joint_test (room : P.Room s) (fit : ((a,v)::l).length + ((b,w)::k).length ≤ 100*s)
    (g : Good P (((a,v)::l) ++ (b,w)::k)) :
    P.Z (word ((a,v)::l) + word ((b,w)::k)) ↔
      P.R.r (walk ((a,v)::l) b ∪ walk ((b,w)::k) a) <
        ((a,v)::l).length + ((b,w)::k).length := by
  rw [← word_append,Atlas.test_at room (by rwa [List.length_append]) g,Dep,cycle,
    walk_append,List.length_append,or_iff_right (by simp)]
  rfl

end Walk
end QIso.Geometry
