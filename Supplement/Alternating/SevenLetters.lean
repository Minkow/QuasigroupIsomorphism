import Supplement.Alternating.Matching

/-!
# An odd-order element and an even inverter on at most seven letters

Cauchy's theorem supplies an element of order three or five. Two spare
letters correct the parity of an inverter, without any assumption about
the splitting of a conjugacy class in the alternating group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Equiv Perm Finset
universe u v
variable {I : Type u} [Fintype I]

local instance (priority := high) subtypeCount (S : Finset I) : Fintype ↥S :=
  Subtype.fintype (fun x => x ∈ S)

theorem inside {S : Finset I} (f : Perm ↥S) :
    (Perm.ofSubtype f).support ⊆ S := by
  intro i hi
  by_contra m
  exact mem_support.mp hi (Perm.ofSubtype_apply_of_not_mem f m)

theorem even_inverter {a b : Perm I} {S : Finset I} (ha : a.support ⊆ S)
    (hb : b.support ⊆ S) (inv : b*a*b⁻¹ = a⁻¹) {i j : I}
    (ij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    ∃ t : Perm I, t.sign = 1 ∧ t.support ⊆ S ∪ {i,j} ∧ t*a*t⁻¹ = a⁻¹ := by
  rcases Int.units_eq_one_or b.sign with s|s
  · exact ⟨b,s,hb.trans subset_union_left,inv⟩
  have dis : _root_.Disjoint (swap i j).support a.support := by
    rw [support_swap ij]
    apply Finset.disjoint_left.mpr
    intro x h m
    rcases mem_insert.mp h with rfl|r
    · exact hi (ha m)
    rw [mem_singleton.mp r] at m
    exact hj (ha m)
  have c := (Perm.disjoint_iff_disjoint_support.mpr dis).commute.eq
  refine ⟨b * swap i j,?_,?_,?_⟩
  · rw [Perm.sign_mul,s,sign_swap ij,Int.units_mul_self]
  · have p := support_mul_le b (swap i j)
    rw [support_swap ij] at p
    exact Finset.Subset.trans p (union_subset_union hb (Finset.Subset.refl _))
  rw [mul_inv_rev,mul_assoc b (swap i j) a,c,←mul_assoc,←mul_assoc,mul_inv_cancel_right,inv]

theorem permutation_pair (D : Type v) [Field D] (n : 84 ≤ Fintype.card I) :
    ∃ (A : Finset I) (a b : Perm I) (k : ℕ), A.card = 7 ∧
      a.support ⊆ A ∧ b.support ⊆ A ∧ a.sign = 1 ∧ b.sign = 1 ∧
      b*a*b⁻¹ = a⁻¹ ∧ a^k = 1 ∧ a^4 ≠ 1 ∧ Odd k ∧ (k : D) ≠ 0 := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := 5)
    (by rw [card_univ]; omega)
  have card : Fintype.card ↥S = 5 := by simp [hs]
  letI : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by rw [card]; omega)
  obtain ⟨k,prime,odd,dvd,notdvd,good⟩ :
      ∃ k : ℕ, k.Prime ∧ Odd k ∧ k ∣ 60 ∧ ¬ k ∣ 4 ∧ (k : D) ≠ 0 := by
    by_cases c : (3 : D) = 0
    · refine ⟨5,by decide,⟨2,rfl⟩,by decide,by decide,?_⟩
      norm_num
      intro h
      have zero : (1 : D) = 0 := by
        calc
          (1 : D) = 2 * 3 - 5 := by ring
          _ = 0 := by rw [c,h]; ring
      exact one_ne_zero zero
    exact ⟨3,by decide,⟨1,rfl⟩,by decide,by decide,by simpa⟩
  letI : Fact k.Prime := ⟨prime⟩
  have h : k ∣ Nat.card (alternatingGroup ↥S) := by
    rw [nat_card_alternatingGroup,Nat.card_eq_fintype_card,card]
    exact dvd
  obtain ⟨u,ord⟩ := exists_prime_orderOf_dvd_card' k h
  obtain ⟨v,e⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    (Perm.cycleType_inv u.val).symm)
  obtain ⟨i,j,ne,x,y⟩ := spare_pair (S := S) (by omega)
  let a : Perm I := Perm.ofSubtype u.val
  have m : a.support ⊆ S := inside _
  have t : Perm.ofSubtype v * a * (Perm.ofSubtype v)⁻¹ = a⁻¹ := by
    unfold a
    rw [←map_inv,←map_mul,←map_mul,e,map_inv]
  obtain ⟨b,l,r,inv⟩ := even_inverter m (inside v) t ne x y
  refine ⟨S ∪ {i,j},a,b,k,?_,m.trans subset_union_left,r,?_,l,inv,?_,?_,odd,good⟩
  · have dis : _root_.Disjoint S ({i,j} : Finset I) := by simp [x,y]
    rw [card_union_of_disjoint dis,hs,card_eq_two.mpr ⟨_,_,ne,rfl⟩]
  · exact (Perm.sign_ofSubtype _).trans (Perm.mem_alternatingGroup.mp u.property)
  · have p : u^k = 1 := orderOf_dvd_iff_pow_eq_one.mp ord.dvd
    exact (map_pow _ _ _).symm.trans ((congrArg Perm.ofSubtype
      (congrArg Subtype.val p)).trans (map_one _))
  intro eq
  apply notdvd
  rw [←ord]
  apply orderOf_dvd_of_pow_eq_one
  apply Subtype.ext
  apply Perm.ofSubtype_injective
  change Perm.ofSubtype (u.val^4) = Perm.ofSubtype (1 : Perm ↥S)
  rw [map_pow,map_one]
  exact eq

end QIso.Supplement.Alternating
