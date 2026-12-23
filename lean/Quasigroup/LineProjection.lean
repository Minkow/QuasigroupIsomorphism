import Quasigroup.FreshReader
import Quasigroup.ProjectPoint

/-! The two fixed lines used to count every completed direction.
Their labelled representatives can be used in distinct realizations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe w
variable {X : Type w} [DecidableEq X] {R : Rank X}
    {S : Finset X} {x y z t : X} {T : List X} {l h r n : ℕ} {u v : Fin l → X}

structure Fork (R : Rank X) (S : Finset X) (x y t : X) (T : List X) (u v : Fin l → X) : Prop where
  tri : R.Triangle S x y t
  fresh : R.Adds (insert x (insert y (insert t S))) T
  left : R.Fan (T.toFinset ∪ S) x t u
  right : R.Fan (T.toFinset ∪ S) y t v

def reference (S : Finset X) (x y t : X) (T : List X) :=
  T.toFinset ∪ insert x (insert y (insert t S))

theorem reference_size (S : Finset X) (x y t : X) (T : List X) :
    (reference S x y t T).card ≤ T.length + S.card + 3 := by
  have := card_union_le T.toFinset (insert x (insert y (insert t S)))
  have := T.toFinset_card_le
  have := card_insert_le x (insert y (insert t S))
  have := card_insert_le y (insert t S)
  have := card_insert_le t S
  unfold reference
  omega

namespace Fork
variable (F : R.Fork S x y t T u v)
include F

theorem projected : R.Triangle (T.toFinset ∪ S) x y t :=
  F.tri.adds F.fresh (R.spans_of_subset
    (((subset_insert _ _).trans (subset_insert _ _)).trans (subset_insert _ _)))
    (R.member (by simp)) (R.member (by simp)) (R.member (by simp))

theorem away (i : Fin l) : ¬ R.Has (insert x (insert y (T.toFinset ∪ S))) (u i) := by
  intro h
  exact F.projected.apex ((F.left.inner i).recover
    ((subset_insert _ _).trans (subset_insert _ _)) (mem_insert_self _ _) h)

theorem supports (i j : Fin l) :
    R.Spans (reference S x y t T) (insert (u i) (insert (v j) (T.toFinset ∪ S))) := by
  let E := reference S x y t T
  have sub : T.toFinset ∪ S ⊆ E := union_subset_union (Subset.refl _)
    (((subset_insert _ _).trans (subset_insert _ _)).trans (subset_insert _ _))
  have hx : x ∈ E := by simp [E,reference]
  have hy : y ∈ E := by simp [E,reference]
  have ht : t ∈ E := by simp [E,reference]
  have a := (F.left.inner i).on.up (insert_subset hx (insert_subset ht sub))
  have b := (F.right.inner j).on.up (insert_subset hy (insert_subset ht sub))
  exact ((R.spans_of_subset sub).with_point b).with_point a

end Fork

namespace Scene
variable [Fintype X] (D : R.Scene h r n)

theorem fork (size : S.card ≤ 2*h+1) (ab : R.Apart S x y) :
    ∃ (t : X) (T : List X) (u v : Fin D.l → X), T.length ≤ 2*h ∧ R.Fork S x y t T u v := by
  let E := insert x (insert y S)
  have cap : E.card ≤ 2*h+3 := by
    have := card_insert_le x (insert y S)
    have := card_insert_le y S
    unfold E
    omega
  obtain ⟨_,h',vol,_⟩ := D.basic_bounds
  have := D.steps
  have := D.space_cost
  have := D.room
  obtain ⟨t,_,away⟩ := R.large le_rfl (show E.card < R.r univ by omega)
  obtain ⟨T,u,v,len,fresh,left,right⟩ := D.wide.two
    (show S ⊆ E from (subset_insert _ _).trans (subset_insert _ _))
    (by simp [E] : x ∈ E) (by simp [E] : y ∈ E)
    (by omega) (by omega) ab away
  refine ⟨t,T,u,v,len,⟨ab,away⟩,?_,left,right⟩
  unfold E at fresh
  rwa [insert_comm t x,insert_comm t y] at fresh

end Scene
end QIso.Geometry.Rank
