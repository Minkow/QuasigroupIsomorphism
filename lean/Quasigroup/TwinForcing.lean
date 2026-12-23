import Quasigroup.TwinPair

/-! Quasisimplicity forces both projections to remain onto after
a normal restriction of index below the orders of the simple quotients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}


theorem large_image [Finite G] [Finite A] (f : G →* A) (surj : Function.Surjective f)
    {K : Subgroup G} (q : Quasi R) (norm : K.Normal) (sub : K ≤ R.comap f)
    (cost : K.index < (center R).index) : K.map f = R := by
  have le : K.map f ≤ R := map_le_iff_le_comap.mpr sub
  have s : (K.map f).subgroupOf R = ⊤ := by
    by_contra h
    have inc : (K.map f).subgroupOf R ≤ center R := by
      intro x hx
      by_contra n
      exact h (q.generate ((norm.map f surj).subgroupOf R) hx n)
    have a := Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_dvd_of_le inc)
    have b := Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite)
      (relIndex_dvd_index_of_le le)
    have c := Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite)
      (K.index_map_dvd surj)
    exact cost.not_ge (a.trans (b.trans c))
  apply le_antisymm le
  intro x hx
  change (⟨x,hx⟩ : R) ∈ (K.map f).subgroupOf R
  rw [s]
  trivial

namespace Pair
variable [Finite G] [Finite A] [Finite B] (T : Pair G A B)

omit [Finite B] in
theorem left_large (a : R.Normal) (b : S.Normal) (q : Quasi R)
    (size : R.index*S.index < (center R).index) :
    Function.Surjective (T.first R S) := by
  have res := large_image T.x T.left q (T.normal a b) inf_le_left (T.price.trans_lt size)
  intro x
  obtain ⟨g,h,e⟩ := mem_map.mp (show x.val ∈ (T.both R S).map T.x from res.symm ▸ x.property)
  exact ⟨⟨g,h⟩,Subtype.ext e⟩

omit [Finite A] in
theorem right_large (a : R.Normal) (b : S.Normal) (q : Quasi S)
    (size : R.index*S.index < (center S).index) :
    Function.Surjective (T.second R S) := by
  have res := large_image T.y T.right q (T.normal a b) inf_le_right (T.price.trans_lt size)
  intro x
  obtain ⟨g,h,e⟩ := mem_map.mp (show x.val ∈ (T.both R S).map T.y from res.symm ▸ x.property)
  exact ⟨⟨g,h⟩,Subtype.ext e⟩

def large (a : R.Normal) (b : S.Normal) (q : Quasi R) (r : Quasi S)
    (size : R.index*S.index < (center R).index)
    (size' : R.index*S.index < (center S).index) : Pair (T.both R S) R S :=
  ⟨T.first R S,T.second R S,T.left_large a b q size,T.right_large a b r size',
    fun g x y => Subtype.ext (T.faithful g.val (congrArg Subtype.val x) (congrArg Subtype.val y))⟩

end Pair

end QIso.Twins
