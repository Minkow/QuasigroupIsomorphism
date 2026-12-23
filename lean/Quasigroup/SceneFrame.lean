import Quasigroup.OriginalRank
import Quasigroup.PairLabel

/-! Four fixed original directions and a mark. Each six-letter
request uses at most ten original entries, within the support bound 64. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset Projective
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    {D : R.Scene h r n}

structure Seeds (D : R.Scene h r n) where
  fixed : Finset D.joint.Dot
  roots : fixed ⊆ D.roots
  size : fixed.card ≤ 4
  free : D.joint.simpleRank.r fixed = 4
  a : D.joint.Dot
  b : D.joint.Dot
  c : D.joint.Dot
  first : a ∈ fixed
  second : b ∈ fixed
  mark : D.joint.simpleRank.Interior ∅ a b c

theorem pick_seeds (D : R.Scene h r n) (four : 4 ≤ r) : Nonempty D.Seeds := by
  obtain ⟨V,len,ind,sub⟩ := D.joint.simpleRank.choose_list D.roots ∅ 4
    (by rw [card_empty]; have := D.ranks; have := D.root_rank; omega)
  simp only [Adds,union_empty,empty,add_zero,len] at ind
  have size := V.toFinset_card_le.trans_eq len
  have low := D.joint.simpleRank.cap V.toFinset
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < V.toFinset.card by omega)
  obtain ⟨P,small,on⟩ := D.lift_roots sub
  obtain ⟨c,_,inside⟩ := D.third_point (small.trans (size.trans four)) (on _ ha) (on _ hb)
    (D.joint.simple_apart ab)
  exact ⟨⟨V.toFinset,sub,size,ind,a,b,_,ha,hb,D.joint.simple_interior inside⟩⟩

namespace Seeds
variable (A : D.Seeds)

def frame : Frame D.joint.Dot where
  N := D.joint.simpleRank
  live := D.joint.simple_live
  simple := D.joint.simple_unique
  a := A.a
  b := A.b
  c := A.c
  refMark := A.mark
  fixed := A.fixed
  first := A.first
  second := A.second
  rich := A.free.ge

theorem support_lift {S : Finset D.joint.Dot} (covered : S ⊆ D.roots) (small : S.card ≤ 6) :
    ∃ P : Finset X, P.card ≤ 10 ∧ 4 ≤ R.r P ∧ ∀ a ∈ A.fixed ∪ S, D.InFlat P a.repr := by
  obtain ⟨P,sz,on⟩ := D.lift_roots (union_subset A.roots covered)
  have cost := sz.trans ((card_union_le _ _).trans (Nat.add_le_add A.size small))
  have le := D.rank_below (P := P) (S := A.fixed) (cost.trans D.ranks)
    (fun a ha => on _ (mem_union_left _ ha))
  exact ⟨P,cost,A.free.ge.trans le,on⟩

end Seeds

omit [Fintype X] in
theorem input_pair {P : Finset X} (high : 4 ≤ R.r P) :
    ∃ x ∈ P, ∃ y ∈ P, R.Apart ∅ x y := by
  obtain ⟨x,hx,fx⟩ := R.large high (show (∅ : Finset X).card < 4 by simp)
  obtain ⟨y,hy,fy⟩ := R.large high (show ({x} : Finset X).card < 4 by simp)
  exact ⟨x,hx,y,hy,fx,fy⟩

end QIso.Geometry.Rank.Scene
