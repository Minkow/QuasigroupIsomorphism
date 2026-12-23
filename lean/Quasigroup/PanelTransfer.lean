import Quasigroup.ExtendPanel

/-! Reading span and line tests, for an old point and for a point
obtained only after a further independent contraction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Presents
open Finset
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    {D : R.Scene h r n} {P Q : Finset X} {x : X}
    {I J : Finset (R.Code h r)} {W : List X}
    {a b c : R.Code h r} {f : R.Code h r → R.Code h r}
    (G : Presents D P I W f)

abbrev val (f : R.Code h r → R.Code h r) := Code.pt ∘ f

include G
theorem test (few : I.card ≤ 8) (len : W.length ≤ volume h r n)
    (sub : J ⊆ I) (inC : c ∈ I) :
    D.joint.Has J c ↔ R.Has (J.image (val f) ∪ W.toFinset) (val f c) := by
  have fit : I.card ≤ n := few.trans (by have := D.ranks; omega)
  have joint := insert_subset inC sub
  rw [Has,G.read joint ((card_le_card joint).trans fit) len,
    G.read sub ((card_le_card sub).trans fit) len,image_insert,← Has,cut_has]

theorem apart (few : I.card ≤ 8) (len : W.length ≤ volume h r n)
    (ia : a ∈ I) (ib : b ∈ I) :
    D.joint.Apart ∅ a b ↔ R.Apart W.toFinset (val f a) (val f b) := by
  have g := G.test few len (empty_subset I) ia
  have k := G.test few len (singleton_subset_iff.mpr ia) ib
  rw [image_empty,empty_union] at g
  rw [image_singleton,singleton_union] at k
  exact ⟨fun t => ⟨mt g.mpr t.left,mt k.mpr t.right⟩,fun t => ⟨mt g.mp t.left,mt k.mp t.right⟩⟩

theorem read_new (small : P.card ≤ r) (few : I.card ≤ 8)
    (cap : W.length ≤ 10*slots h r)
    (qp : Q ⊆ P) (on : R.Has (Q ∪ W.toFinset) x) (out : ¬R.Has W.toFinset x) :
    ∃ d : R.Code h r, d.P = Q ∧ D.InFlat Q d ∧
      ∀ J ⊆ I, D.joint.Has J d ↔ R.Has (J.image (val f) ∪ W.toFinset) x := by
  obtain ⟨d,dp,get⟩ := G.add_point small few cap qp on out
  have e (J) (sub : J ⊆ I) : D.joint.Has J d ↔ R.Has (J.image (val f) ∪ W.toFinset) x := by
    have cost : J.card ≤ n := (card_le_card sub).trans
      (few.trans (by have := D.ranks; omega))
    rw [Has,get J sub,G.read sub cost (by have := D.basic_bounds.2.2.1; omega),← Has,cut_has]
  have h := e ∅ (empty_subset I)
  rw [image_empty,empty_union] at h
  exact ⟨d,dp,⟨mt h.mp out,by rw [← dp]; exact D.supported d⟩,e⟩

theorem third (small : P.card ≤ r) (few : I.card ≤ 8)
    (cap : W.length ≤ 10*slots h r) (ia : a ∈ I) (ib : b ∈ I)
    (z : R.Interior W.toFinset (val f a) (val f b) x) :
    ∃ d : R.Code h r, D.InFlat P d ∧ D.joint.Interior ∅ a b d := by
  have ha := (R.cut_has _ _ _).mp (G.represented a ia)
  have hb := (R.cut_has _ _ _).mp (G.represented b ib)
  have on : R.Has (P ∪ W.toFinset) x :=
    z.on.replace (((R.spans_of_subset subset_union_right).with_point hb).with_point ha)
  obtain ⟨d,_,flat,get⟩ := G.read_new small few cap (Subset.refl _) on z.third
  have pair := get {a,b} (insert_subset ia (singleton_subset_iff.mpr ib))
  have left := get {a} (singleton_subset_iff.mpr ia)
  have right := get {b} (singleton_subset_iff.mpr ib)
  rw [image_insert,image_singleton,insert_union,singleton_union] at pair
  rw [image_singleton,singleton_union] at left right
  exact ⟨d,flat,⟨pair.mpr z.on,mt left.mp z.first,mt right.mp z.second⟩⟩

end QIso.Geometry.Rank.Presents
