import Quasigroup.PanelTransfer

/-! Project a point along a single temporary direction. This is the
rank argument common to intersection of lines and generation by lines. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset Presents
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    (D : R.Scene h r n) {P E : Finset X} {W : List X}
    {x y z t : X} {a b : R.Code h r}

include D in
theorem space_cost : 2*volume h r n + reserve h r ≤ D.M := by
  have := D.basic_bounds.2.2.2
  have := D.capacity
  omega

include D in
theorem project (small : P.card ≤ r) (len : W.length ≤ 8*slots h r)
    (cap : E.card ≤ volume h r n) (data : P ∪ W.toFinset ⊆ E) (ht : t ∈ E)
    (away : ¬ R.Has (P ∪ W.toFinset) t)
    (on : R.Has (P ∪ insert t W.toFinset) z) (out : ¬ R.Has (insert t W.toFinset) z) :
    ∃ (V : List X) (v : X), V.length ≤ slots h r ∧ R.Adds E V ∧
      R.Has (P ∪ (V.toFinset ∪ W.toFinset)) v ∧
      R.Parallel (insert t (V.toFinset ∪ W.toFinset)) z v := by
  have old := adds_one.mpr away
  have w : W.toFinset.card + [t].length + reserve h r ≤ D.K := by
    have := D.basic_bounds.2.1
    have := W.toFinset_card_le
    have := D.steps
    rw [List.length_singleton]
    omega
  have e := D.rich.move (U := [t]) (z := z)
    (subset_union_right.trans data) (by simpa) (subset_union_left.trans data)
    w (by have := D.space_cost; omega) small old (by simpa using on) (by simpa using out)
  obtain ⟨V,v,nv,fresh,von,par⟩ := e
  have low := ((R.cut W.toFinset).cap P).trans small
  exact ⟨V,v,nv.trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans low)),
    fresh,von,by simpa using par⟩

theorem third_point (small : P.card ≤ r) (ha : D.InFlat P a) (hb : D.InFlat P b)
    (pair : D.joint.Apart ∅ a b) :
    ∃ d : R.Code h r, D.InFlat P d ∧ D.joint.Interior ∅ a b d := by
  let I : Finset (R.Code h r) := {a,b}
  have size : I.card ≤ 2 := card_le_two
  have few : I.card ≤ 8 := by omega
  obtain ⟨W,f,len,G⟩ := D.together small few (by simp [I,ha,hb])
  have ia : a ∈ I := by simp [I]
  have ib : b ∈ I := by simp [I]
  obtain ⟨p,h',vol,_⟩ := D.basic_bounds
  have cost := len.trans (Nat.mul_le_mul_right _ size)
  have le : W.length ≤ volume h r n := by omega
  have xy := (G.apart few le ia ib).mp pair
  let E := insert (val f a) (insert (val f b) (W.toFinset ∪ P))
  have inc : W.toFinset ∪ P ⊆ E := (subset_insert _ _).trans (subset_insert _ _)
  have k : W.toFinset.card + h ≤ D.K := by
    have := W.toFinset_card_le
    have := D.steps
    omega
  have cap : E.card ≤ D.M := by
    have := card_insert_le (val f a) (insert (val f b) (W.toFinset ∪ P))
    have := card_insert_le (val f b) (W.toFinset ∪ P)
    have := card_union_le W.toFinset P
    have := W.toFinset_card_le
    have := D.space_cost
    unfold E
    omega
  obtain ⟨V,u,nv,fresh,fan⟩ := D.wide W.toFinset E (subset_union_left.trans inc)
    k cap _ (by simp [E] : val f a ∈ E) _ (by simp [E] : val f b ∈ E) xy
  apply (G.extend (fresh.weaken inc)).third small few (by rw [List.length_append]; omega) ia ib
    (x := u ⟨0,D.positive⟩)
  rw [List.toFinset_append]
  exact fan.inner _

end QIso.Geometry.Rank.Scene
