import Quasigroup.ShortList
import Quasigroup.GroupReply
import Quasigroup.Support

/-! Size of a complete answer on points. The choice of a membership
test affects the implementation cost, but does not affect the bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso
open Finset Equiv
universe u
variable {G : Type u} [Group G] [Finite G]

namespace Short

theorem subset (S : Set G) :
    ∃ L : List G, (∀ g ∈ L, g ∈ S) ∧ groupOf L = Subgroup.closure S ∧
      2^L.length ≤ Nat.card (Subgroup.closure S) := by
  let s := (Set.toFinite S).toFinset.toList
  let member := fun (g : G) (l : List G) => decide (g ∈ groupOf l)
  have ok : ∀ (g : G) (l : List G), member g l = true ↔ g ∈ groupOf l :=
    fun _ _ => decide_eq_true_iff
  have eq : {g | g ∈ s} = S := by ext; simp [s]
  have name : groupOf s = Subgroup.closure S := congrArg Subgroup.closure eq
  have gen := (generates ok s).trans name
  refine ⟨select member s,?_,gen,?_⟩
  · intro g hg
    rw [← eq]
    exact (contained member s).subset hg
  rw [← gen]
  exact short ok s

end Short

namespace Table
variable {α : Type u} [Fintype α] [Nonempty α] (P : Table α) {l : ℕ}
    (limit : Fintype.card α ≤ 2^l)

include limit

theorem tiny_set :
    ∃ R : Finset α, P.gen ↑R = Set.univ ∧ R.card ≤ l+1 := by
  let a := Classical.arbitrary α
  obtain ⟨R,gen,cost⟩ := P.root_count {a}
  simp only [card_singleton,Nat.mul_one] at cost
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (cost.trans limit)
  refine ⟨{a} ∪ R,Set.eq_univ_of_forall (fun x => (P.in_generated _ x).mp ?_),?_⟩
  · rw [gen]
    exact mem_univ x
  refine (card_union_le _ _).trans ?_
  rw [card_singleton]
  omega

theorem size_of_subgroup (H : Subgroup (Perm α)) (ok : ∀ p ∈ H, P.Iso P p) :
    Nat.card H ≤ 2^(l*(l+1)) := by
  obtain ⟨R,gen,b⟩ := P.tiny_set limit
  let restrict := fun (g : H) (x : ↥R) => g.val x.val
  have inj : Function.Injective restrict := by
    intro g h e
    let A := {x | g.val x = h.val x}
    have closed : P.Closed A := by
      intro x y hx hy
      change g.val (P.mul x y) = h.val (P.mul x y)
      rw [ok _ g.property,ok _ h.property]
      exact congrArg₂ P.mul hx hy
    have incl : (↑R : Set α) ⊆ A := fun x hx => congrFun e ⟨x,hx⟩
    exact Subtype.ext (Equiv.ext fun x => P.gen_le closed incl (gen.symm ▸ Set.mem_univ x))
  have h := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := α),Nat.card_eq_fintype_card (α := ↥R),Fintype.card_coe] at h
  rw [pow_mul]
  exact h.trans ((Nat.pow_le_pow_left limit _).trans
    (Nat.pow_le_pow_right (pow_pos (by decide : 0 < (2 : ℕ)) l) b))

end Table
end QIso
