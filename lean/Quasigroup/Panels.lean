import Quasigroup.JointRank

/-! Reading an old family without replacing any of its points. A panel
is any set of codes with supports inside one set and auxiliary lists
contained in one independent list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Code
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {h r n : ℕ}
    {I J : Finset (R.Code h r)} {W : List X} {P : Finset X}
    {a b c : R.Code h r}

structure Fits (P : Finset X) (W : List X) (c : R.Code h r) : Prop where
  support : c.P ⊆ P
  list : c.U.toFinset ⊆ W.toFinset

theorem Fits.enlarge {Q : Finset X} {V : List X}
    (f : Fits P W c) (inc : P ⊆ Q) (le : W.toFinset ⊆ V.toFinset) :
    Fits Q V c := ⟨f.support.trans inc,f.list.trans le⟩

theorem Fits.under (g : Fits P W c) : R.Has (P ∪ W.toFinset) c.pt :=
  c.support.up (union_subset_union g.support g.list)

structure Panel (P : Finset X) (W : List X) (I : Finset (R.Code h r)) : Prop where
  free : R.Adds P W
  fits : ∀ c ∈ I, Fits P W c

theorem Panel.restrict (G : Panel P W I) (le : J ⊆ I) : Panel P W J :=
  ⟨G.free,fun c hc => G.fits c (le hc)⟩

theorem Panel.adjoin (G : Panel P W I) (g : Fits P W c) : Panel P W (insert c I) := by
  refine ⟨G.free,?_⟩
  intro a ha
  rcases mem_insert.mp ha with rfl|h
  · exact g
  · exact G.fits a h

variable [Fintype X] (H : R.Supply h r n)

theorem Supply.panel_rank (G : Panel P W I) (fit : I.card ≤ n)
    (len : W.length ≤ volume h r n) :
    H.joint.r I = (R.cut W.toFinset).r (I.image Code.pt) := by
  refine H.direct fit len (fun c hc => (G.fits c hc).list) (G.free.weaken ?_)
  intro x hx
  obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
  exact (G.fits c hc).support hx

theorem Supply.panel_has (G : Panel P W I) (g : Fits P W c) (fit : I.card < n)
    (len : W.length ≤ volume h r n) :
    H.joint.Has I c ↔ R.Has (I.image Code.pt ∪ W.toFinset) c.pt := by
  rw [Has,H.panel_rank (G.adjoin g) ((card_insert_le _ _).trans fit) len,
    H.panel_rank G fit.le len,image_insert,← Has,cut_has]

theorem Supply.panel_one (free : R.Adds P W) (g : Fits P W c)
    (fit : 0 < n) (len : W.length ≤ volume h r n) :
    H.joint.Has ∅ c ↔ R.Has W.toFinset c.pt := by
  simpa using H.panel_has ⟨free,by simp⟩ g (by simpa using fit) len

theorem Supply.panel_two (free : R.Adds P W) (g : Fits P W a) (k : Fits P W b)
    (fit : 1 < n) (len : W.length ≤ volume h r n) :
    H.joint.Has {a} b ↔ R.Has (insert a.pt W.toFinset) b.pt := by
  simpa using H.panel_has (I := {a}) ⟨free,by simpa using g⟩ k (by simpa using fit) len

theorem Supply.panel_apart (free : R.Adds P W) (g : Fits P W a) (k : Fits P W b)
    (fit : 1 < n) (len : W.length ≤ volume h r n) :
    H.joint.Apart ∅ a b ↔ R.Apart W.toFinset a.pt b.pt := by
  have one := H.panel_one free g (by omega) len
  have two := H.panel_two free g k fit len
  exact ⟨fun e => ⟨mt one.mpr e.left,mt two.mpr e.right⟩,
    fun e => ⟨mt one.mp e.left,mt two.mp e.right⟩⟩

theorem Supply.panel_link (free : R.Adds P W) (g : Fits P W a) (k : Fits P W b)
    (fit : 1 < n) (len : W.length ≤ volume h r n) :
    H.joint.Link ∅ a b ↔ R.Link W.toFinset a.pt b.pt := by
  have left := H.panel_two free g k fit len
  have right := H.panel_two free k g fit len
  exact ⟨fun e => ⟨left.mp e.xy,right.mp e.yx⟩,fun e => ⟨left.mpr e.xy,right.mpr e.yx⟩⟩

theorem Supply.on_support {Q : Finset X}
    (free : R.Adds P W) (g : Fits P W c) (sub : Q ⊆ P)
    (fit : Q.card < n) (len : W.length ≤ volume h r n) :
    H.joint.Has (Q.image H.point) c ↔ R.Has (Q ∪ W.toFinset) c.pt := by
  have h : Panel P W (Q.image H.point) := by
    refine ⟨free,?_⟩
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨singleton_subset_iff.mpr (sub hx),empty_subset _⟩
  rw [H.panel_has h g (card_image_le.trans_lt fit) len,image_image]
  change _ ↔ R.Has (Q ∪ W.toFinset) c.pt
  rw [show (Code.pt ∘ H.point) = id from rfl,image_id]

end QIso.Geometry.Rank
