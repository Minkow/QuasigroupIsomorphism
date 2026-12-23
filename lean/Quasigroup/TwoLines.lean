import Quasigroup.LineFamily

/-! Choose the two long lines *before* the temporary contraction.
The lists used for line selection remain available after it. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe w
variable {X : Type w} [DecidableEq X] {R : Rank X}
    {S E : Finset X} {x y z t : X} {T U : List X} {K h M l : ℕ} {u v : Fin l → X}

theorem Triangle.left (tri : R.Triangle S x y t) : R.Apart S x t :=
  ⟨tri.pair.left,uninsert tri.swap.apex⟩

theorem Triangle.projected (tri : R.Triangle S x y t)
    (both : R.Adds (insert x (insert y (insert t S))) (T ++ U))
    (xt : R.Fan (T.toFinset ∪ S) x t u) (yt : R.Fan (T.toFinset ∪ S) y t v)
    (c : R.Interior (U.toFinset ∪ S) x y z) :
    let B := U.toFinset ∪ (T.toFinset ∪ S)
    R.Triangle B x y t ∧ R.Interior B x y z ∧ R.Fan B x t u ∧ R.Fan B y t v := by
  let I := insert x (insert y (insert t S))
  have incl : S ⊆ I := ((subset_insert _ _).trans (subset_insert _ _)).trans (subset_insert _ _)
  have hx : x ∈ I := by simp [I]
  have hy : y ∈ I := by simp [I]
  have ht : t ∈ I := by simp [I]
  have first := tri.adds both.swap (R.spans_of_subset incl)
    (R.member hx) (R.member hy) (R.member ht)
  rw [List.toFinset_append,union_assoc] at first
  have second := c.adds both.after (R.spans_of_subset (union_subset_union (Subset.refl _) incl))
    (R.member (mem_union_right _ hx)) (R.member (mem_union_right _ hy))
  rw [union_left_comm] at second
  have base := R.spans_of_subset (union_subset_union (Subset.refl T.toFinset) incl)
  have apex := R.member (mem_union_right T.toFinset ht)
  exact ⟨first,second,xt.adds both.before base (R.member (mem_union_right _ hx)) apex,
    yt.adds both.before base (R.member (mem_union_right _ hy)) apex⟩


theorem Wide.two (wide : R.Wide h K M l) (se : S ⊆ E) (hx : x ∈ E) (hy : y ∈ E)
    (fit : S.card + 2*h ≤ K) (cap : E.card+1+h ≤ M)
    (pair : R.Apart S x y) (away : ¬ R.Has E t) :
    ∃ (T : List X) (u v : Fin l → X), T.length ≤ 2*h ∧ R.Adds (insert t E) T ∧
      R.Fan (T.toFinset ∪ S) x t u ∧ R.Fan (T.toFinset ∪ S) y t v := by
  have tri : R.Triangle S x y t := ⟨pair,fun e => away
    (e.up (insert_subset hx (insert_subset hy se)))⟩
  have hE := card_insert_le t E
  obtain ⟨T,u,len,free,xt⟩ := wide S (insert t E) (se.trans (subset_insert _ _))
    (by omega) (by omega) x (mem_insert_of_mem hx) t (mem_insert_self _ _) tri.left
  have room : (T.toFinset ∪ S).card + h ≤ K := by
    have := card_union_le T.toFinset S
    have := T.toFinset_card_le
    omega
  have cap' : (T.toFinset ∪ insert t E).card ≤ M := by
    have := card_union_le T.toFinset (insert t E)
    have := T.toFinset_card_le
    omega
  have inc : T.toFinset ∪ S ⊆ T.toFinset ∪ insert t E :=
    union_subset_union (Subset.refl _) (se.trans (subset_insert _ _))
  have yt := tri.swap.left.adds free (R.spans_of_subset (se.trans (subset_insert _ _)))
    (R.member (mem_insert_of_mem hy)) (R.member (mem_insert_self _ _))
  have hT : t ∈ T.toFinset ∪ insert t E := by simp
  obtain ⟨V,v,len',free',yt'⟩ := wide _ _ inc room cap' y
    (mem_union_right _ (mem_insert_of_mem hy)) t hT yt
  refine ⟨V ++ T,u,v,by rw [List.length_append]; omega,free.merge free',?_⟩
  rw [List.toFinset_append,union_assoc]
  exact ⟨xt.adds free' (R.spans_of_subset inc)
    (R.member (mem_union_right _ (mem_insert_of_mem hx))) (R.member hT),yt'⟩

end QIso.Geometry.Rank
