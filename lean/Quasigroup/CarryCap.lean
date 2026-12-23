import Quasigroup.CarryBlocks

/-! No factor of a residual group needs to be counted against the order of the full product of block actions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
variable {ι : Type v} {f : G →* Perm α}
namespace Blocks
variable (D : Blocks ι f k)

theorem cap [Fintype ι] [Nonempty α] (D : Blocks ι f k) :
    Cap G ((k:ℝ)*Real.logb 2 (Fintype.card α)) := by
  refine Cap.projections (V := fun i => (D.motion i).range) univ
    (fun i => (D.motion i).rangeRestrict) ?_ ?_
  · intro g t
    refine D.full g fun i x h => ?_
    have m : D.motion i g = 1 := congrArg Subtype.val (t i (mem_univ _))
    exact congrArg Subtype.val (Equiv.congr_fun m ⟨x,h⟩)
  intro i _
  apply Cap.small
  have a := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr (D.few i))
  rw [Nat.cast_pow,Real.logb_pow] at a
  exact a

theorem ambient [Fintype ι] [Nonempty α] (D : Blocks ι f k) (large : Fintype.card α ≤ n) :
    Cap G ((k:ℝ)*Real.logb 2 n) := by
  intro U T _ _ _ s j h q e
  exact (D.cap U T s j h q e).trans (mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) (Nat.cast_le.mpr large))
    (Nat.cast_nonneg _))

end Blocks

end QIso.Carry

