import Supplement.Primitive.Estimates
import Quasigroup.ShortAnswer

/-!
# A generator saving in nonabelian groups

Start with a cyclic subgroup of order at least three and then
double at every extension. The resulting half-bit saving absorbs
a small permutation of diagonal factors.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open QIso.Short

theorem large_cycle [Finite G] (na : Nonabelian G) :
    ∃ a : G, 3 ≤ Nat.card (Subgroup.zpowers a) := by
  have t : ∃ a : G, a⁻¹ ≠ a := by
    by_contra! t
    obtain ⟨a,b,h⟩ := na
    exact h (by rw [←t (a*b),mul_inv_rev,t,t])
  obtain ⟨a,p⟩ := t
  have n : a ≠ 1 := fun e => p (by simp [e])
  letI := Fintype.ofFinite (Subgroup.zpowers a)
  let b : Subgroup.zpowers a := ⟨a,Subgroup.mem_zpowers _⟩
  have r : b⁻¹ ≠ b := fun e => p (congrArg Subtype.val e)
  have l : b ≠ 1 := fun e => n (congrArg Subtype.val e)
  have m : b⁻¹ ≠ 1 := inv_ne_one.mpr l
  refine ⟨a,?_⟩
  have c : ({b⁻¹,b,1} : Finset (Subgroup.zpowers a)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_,_,_,r,m,l,rfl⟩
  rw [Nat.card_eq_fintype_card,←c]
  exact Finset.card_le_univ _

theorem fifteen [Finite T] [IsSimpleGroup T] (na : Nonabelian T) : 15 ≤ Nat.card T := by
  obtain ⟨a,t⟩ := large_cycle na
  have p : Subgroup.zpowers a ≠ ⊤ := by
    intro e
    obtain ⟨x,y,h⟩ := na
    obtain ⟨i,rfl⟩ := (show x ∈ Subgroup.zpowers a from e.ge (mem_top _))
    obtain ⟨j,rfl⟩ := (show y ∈ Subgroup.zpowers a from e.ge (mem_top _))
    exact h (((Commute.refl a).zpow_left i).zpow_right j).eq
  rw [←(Subgroup.zpowers a).card_mul_index]
  exact Nat.mul_le_mul t (index_five na _ p)

theorem economical [Finite G] (na : Nonabelian G) :
    ∃ L : List G, groupOf L = ⊤ ∧ 3*2^L.length ≤ 2*Nat.card G := by
  letI : Finite (Subgroup G) := Finite.of_injective
    (fun U : Subgroup G => (U : Set G)) SetLike.coe_injective
  let S := {U : Subgroup G | ∃ L : List G, groupOf L = U ∧ 3*2^L.length ≤ 2*Nat.card U}
  obtain ⟨a,t⟩ := large_cycle na
  have base : Subgroup.zpowers a ∈ S := by
    refine ⟨[a],?_,by change 6 ≤ 2*Nat.card (Subgroup.zpowers a); omega⟩
    simp [groupOf,Subgroup.zpowers_eq_closure]
  obtain ⟨U,⟨L,rfl,w⟩,k⟩ := (Set.toFinite S).exists_maximal ⟨_,base⟩
  have h : groupOf L = ⊤ := by
    apply top_unique
    intro b _
    have v : groupOf L ≤ groupOf (b::L) := by rw [extend]; exact le_sup_right
    have m : b ∈ groupOf (b::L) := Subgroup.subset_closure List.mem_cons_self
    rcases v.eq_or_lt with e|e
    · exact e.ge m
    apply k _ v m
    refine ⟨_,rfl,?_⟩
    rw [List.length_cons,pow_succ]
    linarith [doubles e]
  rw [h,card_top] at w
  exact ⟨L,h,w⟩

theorem economical_aut [Finite G] (na : Nonabelian G) (h : Nat.card G ≤ n) :
    bits (MulAut G) ≤ (lg n - 1/2)*lg n := by
  obtain ⟨L,e,w⟩ := economical na
  let f (a : MulAut G) (i : Fin L.length) := a (L.get i)
  have inj : Function.Injective f := by
    intro a b p
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense e
    intro x m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show x ∈ L from m)
    exact congrFun p i
  have c := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fun,Nat.card_fin] at c
  have v := monotone Nat.card_pos (c.trans (Nat.pow_le_pow_left h _))
  rw [lg_pow] at v
  have l : (2:ℕ)^(2*L.length+1) ≤ n^2 := by
    rw [pow_succ,pow_mul',sq]
    have s := w.trans (Nat.mul_le_mul_left 2 h)
    nlinarith [Nat.pow_le_pow_left s 2]
  have t := floor_bits l
  rw [lg_pow] at t
  push_cast at t
  exact v.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) L.length]))

end QIso.Supplement.Primitive
