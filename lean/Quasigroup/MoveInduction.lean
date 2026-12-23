import Quasigroup.SupportBasis

/-! Replacement over arbitrary supports. Induct on list length, even
with a redundant support. A basis then gives the sharper rank budget. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe w
variable {X : Type w} [DecidableEq X] [Fintype X] {R : Rank X}
    {S E P : Finset X} {z : X} {B U : List X} {K h M l : ℕ}

theorem move_list (wide : R.Wide h K M l) (narrow : R.Narrow K l)
    (hl : 0 < l) (space : M < R.r univ)
    (se : S ⊆ E) (ue : U.toFinset ⊆ E) (pe : B.toFinset ⊆ E)
    (fit : S.card + U.length + (2*h+3)*(B.length+1) ≤ K)
    (cap : E.card + (2*h+3)*(B.length+1) ≤ M)
    (fresh : R.Adds (B.toFinset ∪ S) U)
    (on : R.Has (B.toFinset ∪ (U.toFinset ∪ S)) z)
    (out : ¬ R.Has (U.toFinset ∪ S) z) :
    R.Move S E B.toFinset U z ((2*h+1)*(B.length-1)) := by
  induction B generalizing S with
  | nil => simp only [List.toFinset_nil,empty_union] at on; contradiction
  | cons y B ih =>
    rw [List.toFinset_cons,insert_subset_iff] at pe
    rw [List.toFinset_cons,insert_union,← union_insert] at fresh
    rw [List.toFinset_cons,insert_union,← union_insert,← union_insert] at on
    rw [List.toFinset_cons,List.length_cons,Nat.add_sub_cancel]
    by_cases eq : R.Has (insert y (U.toFinset ∪ S)) z
    · exact Move.trivial (mem_insert_self _ _) (parallel_of_dep eq out)
    rw [← union_insert] at eq
    have bn : 1 ≤ B.length := by
      cases B with
      | nil => simp only [List.toFinset_nil,empty_union] at on; contradiction
      | cons => simp
    rw [List.length_cons,mul_add _ (B.length+1),mul_one] at fit cap
    obtain ⟨V,v,len,free,base,link⟩ := ih (insert_subset pe.1 se) pe.2
      (by have := card_insert_le y S; omega) (by omega) fresh on eq
    rw [union_insert,union_insert] at link
    rw [union_insert,union_insert,← insert_union] at base
    have step : V.length + (2*h+1) ≤ (2*h+1)*B.length := by
      apply (Nat.add_le_add_right len _).trans
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel bn]
    rcases bridge link with done|circuit
    · exact ⟨V,v,by omega,free,base,done⟩
    let D := V.toFinset ∪ S
    let F := insert v (V.toFinset ∪ E)
    have d : D ⊆ F :=
      (union_subset_union (Subset.refl _) se).trans (subset_insert _ _)
    have e : E ⊆ F := subset_union_right.trans (subset_insert _ _)
    have yF := e pe.1
    have P : insert y B.toFinset ⊆ E := insert_subset pe.1 pe.2
    have used : R.Adds (insert y B.toFinset ∪ S) U := by rwa [insert_union,← union_insert]
    have small : R.Spans (insert y B.toFinset ∪ D) {v,y} := by
      apply Spans.with_point _ base
      exact R.spans_of_subset (singleton_subset_iff.mpr (mem_union_left _ (mem_insert_self _ _)))
    have again := (fresh_again free used P se ue).over_span
      (small.union (R.spans_of_subset subset_union_right))
    rw [insert_union,singleton_union] at again
    have cost : V.length + (2*h+1) ≤ (2*h+3)*B.length :=
      step.trans (Nat.mul_le_mul_right _ (by omega))
    rw [mul_add (2*h+3),mul_one] at fit cap
    have dcap : D.card + U.length + (2*h+1) ≤ K := by
      have := card_union_le V.toFinset S
      have := V.toFinset_card_le
      unfold D
      omega
    have ecap : F.card + 1 + h ≤ M := by
      have := card_insert_le v (V.toFinset ∪ E)
      have := card_union_le V.toFinset E
      have := V.toFinset_card_le
      unfold F
      omega
    have second := move_two wide narrow hl space d (ue.trans e)
      (show v ∈ F from mem_insert_self _ _) yF dcap ecap again circuit
    exact Move.join free step (second.basis small)

theorem move_point (wide : R.Wide h K M l) (narrow : R.Narrow K l)
    (hl : 0 < l) (space : M < R.r univ)
    (se : S ⊆ E) (ue : U.toFinset ⊆ E) (pe : P ⊆ E)
    (fit : S.card + U.length + (2*h+3)*((R.cut S).r P+1) ≤ K)
    (cap : E.card + (2*h+3)*((R.cut S).r P+1) ≤ M)
    (fresh : R.Adds (P ∪ S) U)
    (on : R.Has (P ∪ (U.toFinset ∪ S)) z) (out : ¬ R.Has (U.toFinset ∪ S) z) :
    R.Move S E P U z ((2*h+1)*((R.cut S).r P-1)) := by
  obtain ⟨B,sub,_,span,size⟩ := R.list_basis S P
  have inc : B.toFinset ∪ S ⊆ B.toFinset ∪ (U.toFinset ∪ S) :=
    union_subset_union (Subset.refl _) subset_union_right
  have lift := on.replace ((span.up inc).union (R.spans_of_subset subset_union_right))
  exact (move_list wide narrow hl space se ue (sub.trans pe)
    (by rwa [size]) (by rwa [size]) (fresh.weaken (union_subset_union sub (Subset.refl _)))
    lift out).expand sub (by rw [size])

end QIso.Geometry.Rank
