import Quasigroup.TallyRoot

/-! Charge one item per initial target point including unsuccessful seed computations. The empty list of auxiliary axes suffices for every call here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
open Short Schreier
variable (P Q : Table α) (x y : α)

def firstBatch : Batch (initial P x) Q :=
  ⟨0,(List.finRange (Fintype.card α)).map fun i =>
    seed P Q x ((Fintype.equivFin α).symm i)⟩

variable (b : Setup α n z s)
include b

theorem seed_good : (seed P Q x y).Good s [] n z := by
  have room : volume ([] : List Axis.{u}) ≤ 2*s.d := by
    simp only [volume,List.map_nil,List.sum_nil]
    linarith [s.dpos]
  obtain ⟨e,f⟩ : (rootTrace P Q x y).tries = 0 ∧
      (rootTrace P Q x y).log.length ≤ n+2 := Run.measured_count _ _ _ _ _ b.ambient
  constructor
  · have a := Nat.le_mul_of_pos_left (n+2) b.positive
    have c := Nat.le_mul_of_pos_left (n*(n+2)) b.positive
    dsimp only [seed,Item.charge,load]
    omega
  intro c i
  exact ⟨c.size b.ambient,Budget.minimal _ room
    ((Sweep.start x y).measured_groups (initial_set P x).symm (Ink.point x y) (first Q y)
      (singleton x y) c i)⟩

theorem first_good : (firstBatch P Q x).Good s [] n z := by
  refine ⟨Nat.zero_le _,?_,?_⟩
  · rw [firstBatch,List.length_map,List.length_finRange]
    exact b.ambient.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (square b))
  intro a u
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
  exact seed_good _ _ _ _ b

end QIso.Follow.Tally

