import Quasigroup.EnergyChange
import Quasigroup.FullGroup

/-! Multiply the two entropy bounds on one largest coset. The result controls the product of the two losses, even when the coset is much larger than its intersection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A]
  (S : Finset A)

open Entropy

variable (H : AddSubgroup A)

def cut (x : A) := S.filter fun y => y-x ∈ H

omit [Fintype A] in
theorem subset (x : A) : cut S H x ⊆ S := filter_subset _ _

theorem coset_bound (x : A) : num (cut S H x) ≤ Nat.card H := by
  let T := (univ : Finset A).filter fun y => y ∈ H
  have p : num T = Nat.card H := by
    rw [num,Nat.card_eq_fintype_card]
    exact_mod_cast (show T.card = Fintype.card H by simp [T,← Fintype.card_subtype])
  rw [← p]
  refine num_inj (fun y => y-x) ?_ (sub_left_injective.injOn)
  intro y e
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2⟩

omit [Fintype A] in
theorem block_le (x : S) :
    (count (label (fun y : S => y.val) H) x:ℝ) ≤ num (cut S H x.val) := by
  refine num_inj Subtype.val ?_ Subtype.val_injective.injOn
  intro y v
  exact mem_filter.mpr ⟨y.property,(label (fun z : S => z.val) H).iseqv.symm (mem_filter.mp v).2⟩

theorem concentrated [Nonempty S] :
    ∃ x ∈ S, num S * Nat.card H ≤
      2^(value (fun y : S => y.val) H) * num (cut S H x)^2 := by
  let D := label (fun y : S => y.val) H
  obtain ⟨x,_,h,g⟩ := large_block D (Nat.card H) Nat.card_pos
  refine ⟨x.val,x.property,?_⟩
  have h' := h.trans (mul_le_mul_of_nonneg_left (block_le S H x) (by positivity))
  have g' := g.trans (mul_le_mul_of_nonneg_left (block_le S H x) (by positivity))
  rw [Fintype.card_coe] at g'
  have r := mul_le_mul g' h' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans g')
  rw [value_counts,score_split,Real.rpow_add (by norm_num : (0:ℝ)<2),pow_two,
    mul_mul_mul_comm]
  exact r

end QIso.Energy

