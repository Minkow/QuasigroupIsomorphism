import Quasigroup.CarryCover
import Quasigroup.WindowRestrict

/-! Count additive automorphisms by the images of a short generating list. The fixed zero costs no guess, so no additive term is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}

open Entropy.Window
variable (V : Type u) [AddCommGroup V]

def plus : Table V where
  mul := (· + ·)
  left x := (Equiv.addLeft x).bijective
  right x := (Equiv.addRight x).bijective

variable [Fintype V]

theorem additive_code :
    ∃ k : ℕ, 2^k ≤ Fintype.card V ∧ Nat.card (AddAut V) ≤ (Fintype.card V)^k := by
  obtain ⟨R,gen,cost⟩ := (plus V).root_count {0}
  rw [card_singleton,mul_one] at cost
  refine ⟨R.card,cost,?_⟩
  let code := fun (g : AddAut V) (x : ↥R) => g x.val
  have inj : Function.Injective code := by
    intro f g t
    let E := {x | f x = g x}
    have cl : (plus V).Closed E := by
      intro x y i j
      change f (x+y) = g (x+y)
      rw [map_add,map_add]
      exact congrArg₂ _ i j
    have sub : (↑({0} ∪ R) : Set V) ⊆ E := by
      rw [coe_union,coe_singleton]
      refine Set.union_subset (Set.singleton_subset_iff.mpr ?_) ?_
      · exact (map_zero f).trans (map_zero g).symm
      exact fun x h => congrFun t ⟨x,h⟩
    apply AddEquiv.ext
    intro x
    apply (plus V).gen_le cl sub
    rw [← Table.in_generated,gen]
    exact mem_univ x
  have a := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_fun,Nat.card_eq_fintype_card (α := V),
    Nat.card_eq_fintype_card (α := ↥R),Fintype.card_coe] at a

theorem linear_bits (V : Type u) [AddCommGroup V] [Finite V] :
    bits (AddAut V) ≤ (logOrder V)^2 := by
  letI := Fintype.ofFinite V
  obtain ⟨k,e,t⟩ := additive_code V
  have a := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr t)
  rw [Nat.cast_pow,Real.logb_pow] at a
  have l : (k:ℝ) ≤ Real.logb 2 (Fintype.card V) :=
    (logCount_two k).symm.trans_le (logCount_mono e)
  rw [logOrder,Nat.card_eq_fintype_card,sq]
  exact a.trans (mul_le_mul_of_nonneg_right l (logCount_nonneg _))

theorem prod_bits [Finite G] [Finite Γ] : bits (G × Γ) = bits G + bits Γ := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
    (Nat.cast_pos.mpr Nat.card_pos).ne']
  rfl

end QIso.Carry

