import Quasigroup.NameBoardApply
import Quasigroup.AxisLiftRows
import Quasigroup.InsideList

/-! A faithful product of additive actions is inherited by every stabilizer in the record search. Only the register is used for sifting. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000
open Factors AxisLift
variable {l : List Axis.{u}}

structure Model (G : Type u) [Group G] (l : List Axis.{u}) (n : ℕ) where
  map : G →* (space l).T
  faithful : Function.Injective map
  room : Carry.volume l ≤ 2 * Real.logb 2 n

namespace Model
variable (a : Model G l n)

def restrict (H : Subgroup G) : Model H l n :=
  ⟨a.map.comp H.subtype,a.faithful.comp H.subtype_injective,a.room⟩

def rows := ResidualScan.restrict (AxisLift.inputs l) a.map

theorem kernel : start a.rows = ⊥ := by
  rw [rows,ResidualScan.kernel,AxisLift.zero]
  ext g
  rw [Subgroup.mem_comap,Subgroup.mem_bot,Subgroup.mem_bot,← map_one a.map,a.faithful.eq_iff]

def action : MulAction G (Register l) := MulAction.compHom _ a.map

theorem based : letI := a.action
    Sims.Base (⊤ : Subgroup G) (AxisLift.base l) := by
  letI := a.action
  intro g _ h
  apply a.faithful
  rw [map_one]
  exact AxisLift.based l (a.map g) (Subgroup.mem_top _) h

include a
theorem degree (w : Ready n c ε) : Nat.card (Register l) ≤ limit n ε := by
  have p := (AxisLift.card l).trans_le (KnownBoard.tuples w.core.big a.room)
  exact p.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold width; omega)))

theorem order [Finite G] (w : Ready n c ε) :
    Nat.card G ≤ 2^(6*costLog n*costLog n) := by
  apply (Nat.card_le_card_of_injective _ a.faithful).trans
  apply of_log Nat.card_pos
  have h := pow_le_pow_left₀ (Carry.volume_nonneg l)
    (a.room.trans (mul_le_mul_of_nonneg_left (log_upper w.core.big) (by norm_num))) 2
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact (space_bits l).trans (h.trans (by nlinarith))
end Model

end QIso.NameBoard

