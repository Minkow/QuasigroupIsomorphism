import Quasigroup.AxisLiftPrepare
import Quasigroup.AxisLiftPaid

/-! A single list of solved lifts feeds both the group presentation and the cost sum. The two projections are never separate calls to the witness procedure. -/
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
variable [Finite G] [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    (S : List G) (gen : groupOf S = ⊤)
    (D : Cover G (space l).T)
    (size : bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
    (mass : xi D.matrices.ker ≤ allowance n c ε)
    (Q : G → Probe (Register l))
    (legal : ∀ g t, (g,t) ∈ D.joint ↔ (Q g).test (evaluate l t))
    (w : Window n c ε) (law : Laws.{u} c)
    (room : Carry.volume l ≤ 2 * Real.logb 2 n)
set_option maxHeartbeats 4500000

def records :=
  (thin V S).map fun g =>
    let x := solve l (Q g) w law room
    ((g,representative x.receipt.answer),x.weight)

omit [Finite G] [Finite α] in
theorem firstProjection :
    (records l V S Q w law room).map Prod.fst =
      pairs (thin V S) (fun g => pick l (Q g) w law room) := by
  rw [records,List.map_map]
  rfl

omit [Finite G] [Finite α] in
theorem secondProjection :
    ((records l V S Q w law room).map Prod.snd).sum = liftCost l V S Q w law room := by
  rw [records,List.map_map]
  rfl

structure Prepared (G : Type u) [Group G] [Finite G] (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) where
  joint : Supply G l n c ε
  extra : ℕ
  bound : (extra:ℝ) ≤ ((6*costLog n^2:ℕ):ℝ)*fee n c ε

def supply : Prepared G l n c ε := by
  let R := records l V S Q w law room
  let T := R.map Prod.fst
  let E : Cover G (space l).T := {
    joint := groupOf T
    full := by
      unfold T R
      rw [firstProjection]
      exact (restrict (thin V S) (thin_all V ok S gen)
        (fun g => pick l (Q g) w law room)).full }
  have le : E.joint ≤ D.joint := by
    change groupOf T ≤ _
    unfold T R
    rw [firstProjection]
    exact restrict_le D (thin V S) (thin_all V ok S gen)
      (fun g => pick l (Q g) w law room) (fun g _ => valid w law room D Q legal g)
  have h := smaller D E le
  refine ⟨present E V ok (internal T) (internal_all T) (h.1.trans size) (h.2.trans mass),
    (R.map Prod.snd).sum,?_⟩
  unfold R
  rw [secondProjection]
  exact paid l V ok S D size Q w law room

end QIso.AxisLift

