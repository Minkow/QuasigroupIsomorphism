import Quasigroup.RankComparison

/-! The rank agreement argument only uses implication on arbitrary
spans in one direction and implication on lines in the other. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    (D : R.Scene h r n) {P B : Finset X} {Q : Rank (R.Code h r)}
    {c : R.Code h r} {I : Finset (R.Code h r)}

theorem line_span (small : P.card ≤ r) (sub : B ⊆ P) (spans : R.Spans B P)
    (basis : R.r B = B.card)
    (line : ∀ a b c, D.InFlat P a → D.InFlat P b → D.InFlat P c →
      D.joint.Has {a,b} c → Q.Has {a,b} c)
    (flat : D.InFlat P c) : Q.Has (B.image D.point) c := by
  have e := D.restrict_flat small sub spans flat
  let f := fun c => D.InFlat P c ∧ Q.Has (B.image D.point) c
  have start (x) (hx : x ∈ B) : f (D.point x) :=
    ⟨D.contains (sub hx) (basis_nonloop basis hx),Q.member (mem_image_of_mem _ hx)⟩
  apply (D.line_induction ((card_le_card sub).trans small) basis f start _ e).2
  intro a b ha hb c hc on
  have f' := D.flat_closed ha.1 hb.1 on hc
  exact ⟨f',(line a b c ha.1 hb.1 f' on).replace
    (by simpa [Spans] using And.intro ha.2 hb.2)⟩

theorem ranks_match (small : P.card ≤ r)
    (line : ∀ a b c, D.InFlat P a → D.InFlat P b → D.InFlat P c →
      D.joint.Has {a,b} c → Q.Has {a,b} c)
    (dep : ∀ J, (∀ c ∈ J, D.InFlat P c) → ∀ c, D.InFlat P c →
      Q.Has J c → D.joint.Has J c)
    (flat : ∀ c ∈ I, D.InFlat P c) : Q.r I = D.joint.r I := by
  obtain ⟨B,sub,bi,span⟩ := supporting_basis R P
  let T := I ∪ B.image D.point
  have f (c) (h : c ∈ T) : D.InFlat P c := by
    rcases mem_union.mp h with h|h
    · exact flat c h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact D.contains (sub hx) (basis_nonloop bi hx)
  apply compare_equal (T := T) subset_union_left
  · intro J le c hc
    exact dep J (fun x hx => f x (le hx)) c (f c hc)
  have q : Q.Spans (B.image D.point) T := fun c hc =>
    D.line_span small sub span bi line (f c hc)
  apply q.bound.trans
  apply (Q.cap _).trans
  apply card_image_le.trans
  rw [← bi,← D.supply.original_rank (show B.card ≤ n from
    (card_le_card sub).trans (small.trans (by have := D.window; omega)))]
  exact D.joint.mono subset_union_right

end QIso.Geometry.Rank.Scene
