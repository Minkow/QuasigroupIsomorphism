import Quasigroup.LocalSpace

/-! Recoding in a prescribed flat by two short comparisons. The first
move retains the original support, the second changes the support.
In neither comparison is the old list required to avoid the new flat. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    (D : R.Scene h r n) {P Q E : Finset X} {c d : R.Code h r}

theorem compare (g : R.Adds P c.U) (k : R.Adds (c.U.toFinset ∪ P) d.U)
    (left : c.P ⊆ P) (right : d.P ⊆ P)
    (link : R.Link (c.U.toFinset ∪ d.U.toFinset) c.pt d.pt) : D.joint.Link ∅ c d := by
  apply (D.supply.panel_link (g.merge k).swap ⟨left,?_⟩ ⟨right,?_⟩
    (by have := D.ranks; omega) ?_).mpr
  · rwa [List.toFinset_append]
  · rw [List.toFinset_append]
    exact subset_union_left
  · rw [List.toFinset_append]
    exact subset_union_right
  · rw [List.length_append]
    have := c.length
    have := d.length
    have := D.basic_bounds.2.2.1
    omega

theorem refresh (c : R.Code h r) (nonzero : ¬D.joint.Has ∅ c)
    (data : c.P ∪ c.U.toFinset ⊆ E) (cap : E.card ≤ inputSize h r n) :
    ∃ d : R.Code h r, d.P = c.P ∧ R.Adds E d.U ∧ D.joint.Link ∅ c d := by
  have out := mt (D.loop_test c).mpr nonzero
  obtain ⟨b,eq,free,link⟩ := D.encode c.size data (by have := c.length; omega) cap
    c.fresh c.support out
  rw [union_comm] at data
  exact ⟨b,eq,free,D.compare c.fresh (free.weaken data) (Subset.refl _) (by rw [eq]) link⟩

theorem recode (small : P.card ≤ r) (cap : E.card ≤ volume h r n) (mem : D.InFlat P c) :
    ∃ d : R.Code h r, d.P = P ∧ R.Adds E d.U ∧ D.joint.Link ∅ c d := by
  obtain ⟨a,_,b,k⟩ := D.basic_bounds
  let F := P ∪ (c.P ∪ c.U.toFinset)
  have fe : F.card ≤ inputSize h r n := by
    have := c.full
    have := card_union_le P (c.P ∪ c.U.toFinset)
    unfold F
    omega
  obtain ⟨v,eq,free,old⟩ := D.refresh c mem.1 (E := F) subset_union_right fe
  have f : R.Adds (v.P ∪ P) v.U := free.weaken (by
    rw [eq,union_comm]
    exact union_subset_union (Subset.refl _) subset_union_left)
  have fresh := f.weaken (show P ⊆ v.P ∪ P from subset_union_right)
  have mark := (old.test (empty_subset (P.image D.point))).mp mem.2
  have on := (D.supply.on_support f ⟨subset_union_left,Subset.refl _⟩ subset_union_right
    (by have := D.window; omega) (D.small_code v)).mp mark
  have out := mt (D.loop_test v).mpr (mt (old.test (Subset.refl _)).mpr mem.1)
  let L := v.U.toFinset ∪ (v.P ∪ P)
  have support : P ∪ v.U.toFinset ⊆ L ∪ E := by
    rw [union_comm P]
    exact (union_subset_union (Subset.refl _) subset_union_right).trans subset_union_left
  have bound : (L ∪ E).card ≤ inputSize h r n := by
    have := card_union_le L E
    have := card_union_le v.U.toFinset (v.P ∪ P)
    have := card_union_le v.P P
    have := v.size
    have := v.U.toFinset_card_le
    have := v.length
    unfold L at *
    omega
  obtain ⟨d,dp,new,link⟩ := D.encode small support (by have := v.length; omega)
    bound fresh on out
  exact ⟨d,dp,new.weaken subset_union_right,old.trans (D.compare f
    (new.weaken subset_union_left) subset_union_left (by rw [dp]; exact subset_union_right) link)⟩

theorem recode_iff (small : P.card ≤ r) (nonzero : ¬D.joint.Has ∅ c) :
    D.joint.Has (P.image D.point) c ↔ ∃ d : R.Code h r, d.P = P ∧ D.joint.Link ∅ c d := by
  constructor
  · intro on
    obtain ⟨d,e,_,link⟩ := D.recode (E := ∅) small (by simp) ⟨nonzero,on⟩
    exact ⟨d,e,link⟩
  · rintro ⟨d,rfl,link⟩
    exact (link.test (empty_subset _)).mpr (D.supported d)

end QIso.Geometry.Rank.Scene
