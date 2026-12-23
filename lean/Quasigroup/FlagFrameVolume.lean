import Quasigroup.FlagFrameAccount

/-! The remaining active spaces occupy at most the original number of bits, even with zero-dimensional rows or when none remain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
open Finset
variable {I : Type v} {A : I → Axis.{u}}
namespace Atlas
variable (F : Atlas A)
variable [Fintype I]

theorem row_length (i : I) : (F i).entries.length ≤ FlagBudget.height F.record := by
  rw [F.height]
  exact single_le_sum (f := fun i => (F i).entries.length) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem count : Fintype.card F.Key ≤ FlagBudget.height F.record := by
  rw [Fintype.card_sigma,F.height]
  apply sum_le_sum
  intro i _
  rw [Fintype.card_coe]
  exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)

omit [Fintype I] in
theorem remaining (i : I) :
    ∑ a : ↥(F.active i), a.val.slot.mass.val ≤ logOrder (A i).V := by
  rw [← sum_subtype (F.active i) (fun _ => Iff.rfl) (fun a => a.slot.mass.val),
    ← (F i).bits,FlagBudget.load,row,List.map_map,←List.sum_toFinset _ (F i).valid.nodup]
  simp only [Function.comp_def,Mark.weight]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => logCount_nonneg _)

theorem bits : logOrder (Tuple F.block) ≤ logOrder (Tuple A) := by
  rw [logOrder,logOrder,Tuple,Tuple,Nat.card_pi,Nat.card_pi,Nat.cast_prod,Nat.cast_prod,
    Real.logb_prod _ _ (fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'),
    Real.logb_prod _ _ (fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'),Fintype.sum_sigma]
  exact sum_le_sum (fun i _ => F.remaining i)

theorem volume : Nat.card (Tuple F.block) ≤ Nat.card (Tuple A) := by
  by_contra! h
  exact F.bits.not_gt (Real.logb_lt_logb (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_lt.mpr h))

theorem big (h : FlagBudget.Normal τ F.record) (j : F.Key) :
    20*τ ≤ logOrder (F.block j).V := by
  exact (h _ (F.mem_record j.1)).active j.2.val.slot.mass
    (List.mem_map.mpr ⟨_,F.key_mem j,by simp [Mark.piece,F.key_live]⟩)

end Atlas

end QIso.FlagFrame

