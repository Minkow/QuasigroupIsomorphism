import Quasigroup.AxisLiftFind
import Quasigroup.KnownBoardRefine

/-! Thin the visible generators before requesting any lifts. Generate a smaller joint group by solving a single auxiliary board at each retained point generator. -/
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

def thin : List G := Short.select (Sims.member V (Nat.card α)) S

omit [Finite G] in
include ok gen in
theorem thin_all : groupOf (thin V S) = ⊤ :=
  (Short.generates (Sims.decides le_rfl ok) S).trans gen

include ok size w in
theorem thin_bound : (thin V S).length ≤ 6*costLog n^2 := by
  have a := Short.short (Sims.decides le_rfl ok) S
  have b := Nat.card_le_card_of_injective _ (groupOf (thin V S)).subtype_injective
  have i : Nat.card G ≤ Nat.card D.joint := Nat.card_le_card_of_surjective D.point D.onto
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (a.trans (b.trans (i.trans (group_order D w.big size))))

def prepare : Supply G l n c ε :=
  refineSupply D size mass V ok (thin V S) (thin_all V ok S gen)
    (fun g => pick l (Q g) w law room) (fun g _ => valid w law room D Q legal g)

def liftCost :=
  ((thin V S).map fun g => (solve l (Q g) w law room).weight).sum

omit [Group G] [Finite G] in
theorem list_bound (L : List G) :
    ((L.map fun g => (solve l (Q g) w law room).weight).sum : ℝ) ≤
      L.length * fee n c ε := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (solve l (Q x) w law room).paid ih

include ok size in
theorem paid : (liftCost l V S Q w law room : ℝ) ≤
    ((6*costLog n^2:ℕ):ℝ) * fee n c ε :=
  (list_bound l Q w law room (thin V S)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (thin_bound l V ok S D size w))
      (by unfold fee; positivity))

end QIso.AxisLift

