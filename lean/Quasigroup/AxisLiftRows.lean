import Quasigroup.AxisLiftKeys
import Quasigroup.KnownBoardApply

/-! When lifting a prescribed point generator, the acting group is the entire product of the auxiliary linear groups. Its simultaneous matrix kernel is trivial. This use of the comparison routine does not invoke position lifting recursively. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
variable (a : Axis.{u})
set_option maxHeartbeats 2500000
open KnownBoard
variable (l : List Axis.{u})

def inputs : ShearPlan.Keys (axes l) → Input (space l).T :=
  ResidualScan.restrict (ShearPlan.inputs (axes l)) (rowMap l)

theorem separated : Function.Injective (fun j => (inputs l j).p) :=
  ShearPlan.separated (axes l)

theorem sum_size : PrimeCuts.volume (inputs l) = Carry.orders l :=
  (ShearPlan.volume_eq (axes l)).trans (KnownBoard.volume l)

theorem zero : start (inputs l) = ⊥ := by
  rw [inputs,ResidualScan.kernel,ShearPlan.trivial]
  ext g
  rw [Subgroup.mem_comap,Subgroup.mem_bot,Subgroup.mem_bot]
  change rowMap l g = 1 ↔ _
  rw [←map_one (rowMap l),(KnownBoard.faithful l).eq_iff]

theorem card : Nat.card (Register l) = Carry.orders l := by
  induction l with
  | nil => exact Nat.card_unique (α := PUnit.{u+1})
  | cons a l ih =>
    change Nat.card (Register l × a.V) = Nat.card a.V * Carry.orders l
    rw [Nat.card_prod,ih,mul_comm]

def base (l : List Axis.{u}) : List (Register l) :=
  letI := Fintype.ofFinite (Register l)
  Finset.univ.toList

theorem based : Sims.Base (⊤ : Subgroup (space l).T) (base l) :=
  fun g _ h => faithful l g fun x => h x (by simp [base])

end QIso.AxisLift

