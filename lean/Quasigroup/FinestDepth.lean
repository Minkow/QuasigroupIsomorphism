import Quasigroup.FinestShift
import Quasigroup.FinestImage

/-! A bound on the nilpotency class and on the derived length of the full flag kernel. Length is measured by the number of irreducible sections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing
variable (S : Series p G V)

open Separation

theorem level_shifts (H : Subgroup G) (V : Type u) [AddCommGroup V] [DistribMulAction G V]
    (i : ℕ) : level H (i+1) ≤ shifts H V (i+1) := by
  induction i with
  | zero => exact once H V
  | succ i ih =>
    exact (commutator_mono ih (once H V)).trans (add_shift H V (i+1) 1)

namespace Series
variable (f : Function.Injective (SmallSlot.action G V))

theorem exhaust (n : ℕ) (room : Fintype.card S.I ≤ n) :
    layer S.changeGroup.ker V n = ⊤ := by
  apply top_unique
  intro x _
  apply (by_words _ x).mpr
  exact fun l h b => S.nil l (fun g a => S.fixed (h g a)) (b.symm ▸ room) x

include f

theorem clear {r : ℕ} (room : Fintype.card S.I ≤ r) :
    shifts S.changeGroup.ker V r = ⊥ := by
  apply bot_unique
  intro g m
  apply mem_bot.mpr
  apply f
  rw [map_one]
  apply AddEquiv.ext
  intro x
  have h := m.2 0 x (by rw [zero_add,S.exhaust _ room]; exact AddSubgroup.mem_top _)
  rw [layer_zero,AddSubgroup.mem_bot,sub_eq_zero] at h
  exact h

theorem class_bound : ClassLE S.changeGroup.ker (Fintype.card S.I - 1) := by
  apply bot_unique
  exact (level_shifts _ V _).trans (S.clear f (by omega)).le

theorem log_bound {r : ℕ} (room : Fintype.card S.I ≤ 2^r) :
    derived S.changeGroup.ker r = ⊥ := by
  have pos := Nat.two_pow_pos r
  apply bot_unique
  refine (doubles _ _).trans ?_
  have h := level_shifts S.changeGroup.ker V (2^r-1)
  rw [Nat.sub_add_cancel pos] at h
  exact h.trans (S.clear f room).le

end Series

end QIso.Finest

