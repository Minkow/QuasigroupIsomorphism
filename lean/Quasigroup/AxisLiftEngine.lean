import Quasigroup.AxisLiftRows
import Quasigroup.AxisLiftEncoded

/-! Solve one auxiliary lifting request using the single product representation. The solver has no dependency on the outer position tests. -/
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
variable (q : Probe (Register l))
    (w : Window n c ε) (law : Laws.{u} c)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
set_option maxHeartbeats 5200000

def board : Board (space l).T := by
  letI := Fintype.ofFinite (Register l)
  exact ⟨Register l × Register l,inferInstance,inferInstance,q.left,q.right⟩

theorem board_iff (g : (space l).T) : (board l q).Match g ↔ q.test (evaluate l g) :=
  ⟨fun h x y => h (x,y),fun h x => h x.1 x.2⟩

def solve : Result (board l q) n c ε := by
  have v := KnownBoard.tuples w.big room
  have p : Nat.card (Register l) ≤ 2^(2*costLog n) := (card l).trans_le v
  apply KnownBoard.compare w law (inputs l) _ (product_gen l) _ _ ((sum_size l).trans_le v)
    (separated l) _ _ (based l)
  · exact p.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · change Nat.card (Register l × Register l) ≤ _
    rw [Nat.card_prod]
    exact (Nat.mul_le_mul p p).trans (by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  · rw [zero]
    infer_instance
  · rw [zero,Nat.card_unique]
    exact one_le_pow₀ (by decide)

end QIso.AxisLift

