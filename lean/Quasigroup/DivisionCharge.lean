import Quasigroup.BlockExponent

/-! Pay for each piece separately and sum by cardinality. This
also handles unequal blocks when the image is trivial. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

open Equiv MulAction Factors Subgroup
open Equiv
namespace Division
variable (p : Division S D R)
include p

theorem equal_blocks [Nontrivial p.action.range] (B C : Label D R) :
    B.val.card = C.val.card := by
  letI := p.primitive_if_moves
  obtain ⟨t,e⟩ := MulAction.exists_smul_eq p.action.range B C
  obtain ⟨g,rfl⟩ := p.action.rangeRestrict_surjective t
  rw [←e]
  exact (p.same_size g B).symm

theorem uniform_blocks [Nontrivial p.action.range] (B : Label D R) :
    (blocks D R).card * B.val.card = D.card := by
  rw [← p.mass]
  have h : ∑ C ∈ blocks D R, C.card = ∑ _ ∈ blocks D R, B.val.card :=
    sum_congr rfl fun C m => p.equal_blocks ⟨C,m⟩ B
  rw [h,sum_const,smul_eq_mul]

variable {β : ℕ} (size : Nat.card p.action.range ≤ (blocks D R).card^β)
include size

theorem price (B : Label D R) :
    Nat.card p.action.range * B.val.card^β ≤ D.card^β := by
  rcases subsingleton_or_nontrivial p.action.range with h|h
  · rw [Nat.card_unique,one_mul]
    exact Nat.pow_le_pow_left (card_le_card (block_subset B)) _
  refine (Nat.mul_le_mul_right _ size).trans_eq ?_
  rw [←mul_pow,p.uniform_blocks B]

theorem total_price :
    Nat.card p.action.range * (∑ B ∈ blocks D R, B.card^(β+1)) ≤ D.card^(β+1) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ B ∈ blocks D R, D.card^β * B.card := by
      apply sum_le_sum
      intro B m
      rw [pow_succ,←mul_assoc]
      exact Nat.mul_le_mul_right _ (p.price size ⟨B,m⟩)
    _ = _ := by rw [←Finset.mul_sum,p.mass,←pow_succ]

end Division
end QIso.Soluble
