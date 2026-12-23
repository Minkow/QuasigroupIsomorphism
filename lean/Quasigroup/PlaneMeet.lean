import Quasigroup.ProjectPoint

/-! In a fixed short flat two coplanar lines have a common nonloop.
The fresh point is recoded on the original support. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset Presents
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    (D : R.Scene h r n) {P : Finset X} {a b c d : R.Code h r}

theorem off_line (wide : 2 ≤ r) (small : P.card ≤ r)
    (ha : D.InFlat P a) (hb : D.InFlat P b) (hc : D.InFlat P c) (hd : D.InFlat P d)
    (away : ¬D.joint.Has {a,b} c)
    (on : D.joint.Has {a,b,c} d) (out : ¬D.joint.Has {c} d) :
    ∃ e, D.InFlat P e ∧ D.joint.Has {a,b} e ∧ D.joint.Has {c,d} e := by
  let I : Finset (R.Code h r) := {a,b,c,d}
  have size : I.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_three)
  have few : I.card ≤ 8 := by omega
  obtain ⟨W,f,len,G⟩ := D.together small few (by simp [I,ha,hb,hc,hd])
  have ia : a ∈ I := by simp [I]
  have ib : b ∈ I := by simp [I]
  have ic : c ∈ I := by simp [I]
  have id' : d ∈ I := by simp [I]
  obtain ⟨p,h',vol,_⟩ := D.basic_bounds
  have cost := len.trans (Nat.mul_le_mul_right _ size)
  have fit : W.length ≤ volume h r n := by omega
  have pair : ({a,b} : Finset (R.Code h r)) ⊆ I :=
    insert_subset ia (singleton_subset_iff.mpr ib)
  have other : ({c,d} : Finset (R.Code h r)) ⊆ I :=
    insert_subset ic (singleton_subset_iff.mpr id')
  have h₁ := mt (G.test few fit pair ic).mpr away
  have h₂ := (G.test few fit (insert_subset ia (insert_subset ib
    (singleton_subset_iff.mpr ic))) id').mp on
  have h₃ := mt (G.test few fit (singleton_subset_iff.mpr ic) id').mpr out
  rw [image_insert,image_singleton] at h₁
  rw [image_insert,image_insert,image_singleton,insert_union,insert_union,singleton_union] at h₂
  rw [image_singleton,singleton_union] at h₃
  let Q : Finset X := {val f a,val f b}
  let E := insert (val f c) (Q ∪ (W.toFinset ∪ P))
  have qe : Q ∪ W.toFinset ⊆ E := (union_subset_union (Subset.refl _) subset_union_left).trans
    (subset_insert _ _)
  have inc : W.toFinset ∪ P ⊆ E := subset_union_right.trans (subset_insert _ _)
  have q : Q.card ≤ 2 := card_le_two
  have cap : E.card ≤ volume h r n := by
    have := card_insert_le (val f c) (Q ∪ (W.toFinset ∪ P))
    have := card_union_le Q (W.toFinset ∪ P)
    have := card_union_le W.toFinset P
    have := W.toFinset_card_le
    unfold E
    omega
  obtain ⟨V,v,nv,fresh,von,par⟩ := D.project (q.trans wide) (by omega) cap qe
    (show val f c ∈ E from mem_insert_self _ _) h₁
    (by unfold Q; rw [insert_union,singleton_union]; exact h₂) h₃
  let U := (V ++ W).toFinset
  have eq : U = V.toFinset ∪ W.toFinset := List.toFinset_append
  rw [← eq] at von par
  have H := G.extend (fresh.weaken inc)
  have ax := (R.cut_has _ _ _).mp (H.represented a ia)
  have bx := (R.cut_has _ _ _).mp (H.represented b ib)
  have span : R.Spans (P ∪ U) Q := by
    intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact ax
    · rw [mem_singleton.mp e]
      exact bx
  have inside := von.replace (span.union (R.spans_of_subset subset_union_right))
  obtain ⟨e,_,flat,read⟩ := H.read_new small few (by rw [List.length_append]; omega)
    (Subset.refl _) inside (uninsert par.other)
  refine ⟨e,flat,(read _ pair).mpr ?_,(read _ other).mpr ?_⟩
  · rw [image_insert,image_singleton]
    exact von
  · rw [image_insert,image_singleton,insert_union,singleton_union,insert_comm]
    exact par.xy

theorem meet (wide : 2 ≤ r) (small : P.card ≤ r)
    (ha : D.InFlat P a) (hb : D.InFlat P b) (hc : D.InFlat P c) (hd : D.InFlat P d)
    (ab : D.joint.Apart ∅ a b) (cd : D.joint.Apart ∅ c d)
    (plane : D.joint.r {a,b,c,d} ≤ 3) :
    ∃ e, D.InFlat P e ∧ D.joint.Has {a,b} e ∧ D.joint.Has {c,d} e := by
  by_cases existing : D.joint.Has {a,b} c
  · exact ⟨c,hc,existing,D.joint.member (mem_insert_self _ _)⟩
  have rank : D.joint.r {a,b} = 2 := by simpa using ab.symm.rank
  have three : D.joint.r {a,b,c} = 3 := by
    rw [Finset.pair_comm b c,insert_comm a c,gain existing,rank]
  have on : D.joint.Has {a,b,c} d := by
    apply le_antisymm _ (D.joint.mono (subset_insert _ _))
    rw [three,insert_comm d a,insert_comm d b,Finset.pair_comm d c]
    exact plane
  exact D.off_line wide small ha hb hc hd existing on cd.right

end QIso.Geometry.Rank.Scene
