import Quasigroup.MoveTwo

/-! Greedy support compression and composing replacements. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe w
variable {X : Type w} [DecidableEq X] {R : Rank X} {P S E : Finset X}
    {B U V : List X} {v y z : X} {k k' : ℕ}

theorem list_basis (R : Rank X) (S P : Finset X) :
    ∃ B : List X, B.toFinset ⊆ P ∧ R.Adds S B ∧ R.Spans (B.toFinset ∪ S) P ∧
      B.length = (R.cut S).r P := by
  suffices ∃ B : List X, B.toFinset ⊆ P ∧ R.Adds S B ∧ R.Spans (B.toFinset ∪ S) P by
    obtain ⟨L,sub,free,span⟩ := this
    refine ⟨L,sub,free,span,?_⟩
    apply Nat.add_right_cancel (m := R.r S)
    rw [cut_rank,← show R.r (L.toFinset ∪ S) = _ from free]
    exact (span.union (R.spans_of_subset subset_union_right)).same
      (R.spans_of_subset (union_subset_union sub (Subset.refl _)))
  induction P using Finset.induction_on with
  | empty => exact ⟨[],by simp,adds_nil _ _,R.spans_of_subset (empty_subset _)⟩
  | @insert a P _ ih =>
    obtain ⟨L,sub,free,span⟩ := ih
    by_cases e : R.Has (L.toFinset ∪ S) a
    · exact ⟨L,sub.trans (subset_insert _ _),free,span.with_point e⟩
    refine ⟨a::L,by rw [List.toFinset_cons]; exact insert_subset_insert _ sub,free.adjoin e,?_⟩
    rw [List.toFinset_cons,insert_union]
    exact span.adjoin a

theorem Move.basis {P' : Finset X} (h : R.Move S E P' U z k)
    (span : R.Spans (P ∪ S) P') : R.Move S E P U z k := by
  obtain ⟨V,v,len,free,hv,e⟩ := h
  have inc : P ∪ S ⊆ P ∪ (V.toFinset ∪ S) := union_subset_union (Subset.refl _) subset_union_right
  exact ⟨V,v,len,free,hv.replace ((span.up inc).union
    (R.spans_of_subset subset_union_right)),e⟩

theorem Move.join (free : R.Adds E V) (len : V.length + k ≤ k')
    (rest : R.Move (V.toFinset ∪ S) (insert v (V.toFinset ∪ E)) P U z k) :
    R.Move S E P U z k' := by
  obtain ⟨L,x,n,g,h,e⟩ := rest
  refine ⟨L ++ V,x,by rw [List.length_append]; omega,free.merge (g.weaken (subset_insert _ _)),?_⟩
  rw [List.toFinset_append,union_assoc]
  exact ⟨h,e⟩

theorem fresh_again (free : R.Adds E V) (used : R.Adds (P ∪ S) U)
    (ps : P ⊆ E) (se : S ⊆ E) (ue : U.toFinset ⊆ E) :
    R.Adds (P ∪ (V.toFinset ∪ S)) U := by
  have he := (used.merge (free.weaken (union_subset ue (union_subset ps se)))).before
  rw [union_left_comm]
  exact he

/-- Undo the temporary contraction by y. Either v already represents
z or y,v,z form exactly the circuit needed for the rank-two step. -/
theorem bridge (link : R.Parallel (insert y S) z v) :
    R.Parallel S z v ∨ R.Interior S v y z := by
  by_cases eq : R.Has (insert v S) z
  · exact Or.inl (parallel_of_dep eq (uninsert link.nonzero))
  exact Or.inr ⟨link.yx,eq,link.nonzero⟩

end QIso.Geometry.Rank
