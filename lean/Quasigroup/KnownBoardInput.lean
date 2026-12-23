import Quasigroup.KnownBoardSupply

/-! An explicit generating list for a joint cover suffices. Shortening sifts against an action on at most n plus n squared points, with no enumeration of the joint group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}

theorem base_size [Finite α] (p : 0 < n) (count : Nat.card α ≤ n)
    (room : Carry.volume l ≤ 2*Real.logb 2 n) : Nat.card (Domain α l) ≤ n+n^2 := by
  rw [Domain,Nat.card_sum,volume]
  refine Nat.add_le_add count ?_
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr (Carry.orders_pos l)) (by positivity)).mp
  rw [Carry.log_orders,Nat.cast_pow,Real.logb_pow]
  norm_num
  exact room

variable [Finite G] [MulAction G α] [Finite α] (D : Cover G (space l).T)
    (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    (S : List D.joint) (gen : groupOf S = ⊤)
    (size : bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
    (mass : xi D.matrices.ker ≤ allowance n c ε)

def present : Supply G l n c ε := by
  let f := member D V
  refine ⟨D,Short.select f S,(Short.generates (yes D V ok) S).trans gen,?_,size,mass⟩
  exact (Short.short (yes D V ok) S).trans
    (Nat.card_le_card_of_injective _ (groupOf (Short.select f S)).subtype_injective)

theorem present_sub {g : D.joint} (h : g ∈ (present D V ok S gen size mass).keys) : g ∈ S :=
  (Short.contained (member D V) S).subset h

end QIso.KnownBoard

