import Supplement.AlternatingGroup.Count

/-!
# The order-three classes in the alternating group

A repeated cycle length provides an odd centralizer element.
Consequently the type of a product of at least two disjoint
three-cycles is one conjugacy class even in the alternating group.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

variable {x y : alternatingGroup I}

theorem repeated {k : ℕ} (hk : 2 ≤ k)
    (hx : x.val.cycleType = Multiset.replicate k 3)
    (hy : y.val.cycleType = Multiset.replicate k 3) : IsConj x y := by
  have fail : ¬centralizer {x.val} ≤ alternatingGroup I := by
    intro h
    have z := count_le_one_of_centralizer_le_alternating h 3
    rw [hx,Multiset.count_replicate_self] at z
    omega
  obtain ⟨c,hc,nc⟩ := Set.not_subset.mp fail
  have neg : sign c = -1 :=
    (Int.units_eq_one_or _).resolve_left (fun e => nc (mem_alternatingGroup.mpr e))
  have e := isConj_iff_cycleType_eq.mpr (hx.trans hy.symm)
  obtain ⟨s,t⟩ := isConj_iff.mp e
  apply isConj_iff.mpr
  rcases Int.units_eq_one_or (sign s) with pos|bad
  · exact ⟨⟨s,mem_alternatingGroup.mpr pos⟩,Subtype.ext t⟩
  have even : s * c ∈ alternatingGroup I := by
    rw [mem_alternatingGroup, Perm.sign_mul,bad,neg,neg_mul_neg,one_mul]
  refine ⟨⟨_,even⟩,Subtype.ext ?_⟩
  change s * c * x.val * (s*c)⁻¹ = y.val
  rw [mul_assoc s,mem_centralizer_singleton_iff.mp hc,←mul_assoc,mul_inv_rev,←mul_assoc,
    mul_inv_cancel_right,t]

theorem cycle_map (e : MulAut (alternatingGroup I)) (h : IsConj x y) :
    (e x).val.cycleType = (e y).val.cycleType := by
  obtain ⟨c,u⟩ := isConj_iff.mp h
  subst y
  rw [map_mul,map_mul,map_inv]
  exact isConj_iff_cycleType_eq.mp (isConj_iff.mpr ⟨(e c).val,rfl⟩)

theorem order_type (e : MulAut (alternatingGroup I)) (hx : x.val.IsThreeCycle) :
    ∃ k, 0 < k ∧ 3*k ≤ Fintype.card I ∧ (e x).val.cycleType = Multiset.replicate k 3 := by
  have ord (a : alternatingGroup I) : orderOf a.val = orderOf a :=
    orderOf_injective (alternatingGroup I).subtype Subtype.coe_injective a
  have u : orderOf (e x).val = 3 := by
    rw [ord,e.orderOf_eq,←ord x,hx.orderOf]
  obtain ⟨k,t⟩ := cycleType_prime_order (σ := (e x).val) (by rw [u]; decide)
  rw [u] at t
  refine ⟨k+1,by omega,?_,t⟩
  have h := (sum_cycleType (e x).val).le.trans (card_le_univ _)
  rwa [t, Multiset.sum_replicate,smul_eq_mul, mul_comm (k+1) 3] at h

theorem no_split (h : 5 ≤ Fintype.card I) {k : ℕ} (hp : 0 < k)
    (hx : x.val.cycleType = Multiset.replicate k 3)
    (hy : y.val.cycleType = Multiset.replicate k 3) : IsConj x y := by
  by_cases e : k = 1
  · subst k
    exact alternatingGroup.isThreeCycle_isConj h (by simpa [IsThreeCycle] using hx)
      (by simpa [IsThreeCycle] using hy)
  exact repeated (by omega : 2 ≤ k) hx hy

theorem class_card (h : 5 ≤ Fintype.card I) (e : MulAut (alternatingGroup I)) {k l : ℕ}
    (hp : 0 < k) (hx : x.val.cycleType = Multiset.replicate k 3)
    (hy : (e x).val.cycleType = Multiset.replicate l 3) :
    (block I k).card ≤ (block I l).card := by
  refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
  intro w t
  exact mem_filter.mpr ⟨mem_univ _,(cycle_map e (no_split h hp (mem_filter.mp t).2 hx)).trans hy⟩

theorem alternatives (h : 5 ≤ Fintype.card I) (e : MulAut (alternatingGroup I))
    (hx : x.val.IsThreeCycle) : IsConj x (e x) ∨
      (Fintype.card I = 6 ∧ (e x).val.cycleType = Multiset.replicate 2 3) := by
  obtain ⟨k,hk,m,hy⟩ := order_type e hx
  have hx' : x.val.cycleType = Multiset.replicate 1 3 := by simpa using hx.cycleType
  by_cases u : k = 1
  · exact Or.inl (no_split h (by decide : 0 < 1) hx' (u ▸ hy))
  have eq : (block I k).card = (block I 1).card := by
    refine le_antisymm (class_card h e.symm hk hy ?_)
      (class_card h e (by decide : 0 < 1) hx' hy)
    rwa [MulEquiv.symm_apply_apply]
  have one := count_eq (I := I) (by decide : 0 < 1) (by omega)
  have pos : 0 < (block I 1).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx'⟩⟩
  have d : denom (Fintype.card I) k = denom (Fintype.card I) 1 := by
    apply Nat.mul_left_cancel pos
    rw [one,←eq,count_eq hk m]
  have small : k = 2 := by
    by_contra v
    exact (compare_large (by omega : 3 ≤ k) m).ne d
  subst k
  have six : Fintype.card I = 6 := by
    by_contra v
    exact (compare_two (by omega : 7 ≤ Fintype.card I)).ne d
  exact Or.inr ⟨six,hy⟩

end QIso.Supplement.AltAction
