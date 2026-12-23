import Quasigroup.AxisLiftPoints

/-! Encode all tests as equality of two colors on pairs of register vectors. Both palettes use the same list, so the labels are bounded independently of the raw color type. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
variable {ε : ℝ}
open Shifts
variable (a : Axis.{u})
set_option maxHeartbeats 2500000

structure Probe (X : Type u) where
  left : X × X → ℕ
  right : X × X → ℕ
  small : ∀ x, left x < 2*Nat.card (X × X) ∧ right x < 2*Nat.card (X × X)

namespace Probe
variable {X : Type u} [Finite X] {C : Type v}

def test (q : Probe X) (f : X → X) := ∀ x y, q.left (x,y) = q.right (f x,f y)

variable (r s : X × X → C)

def number : Probe X := by
  letI := Fintype.ofFinite X
  let L := Board.palette r s
  refine ⟨fun x => L.idxOf (r x),fun x => L.idxOf (s x),?_⟩
  have p : 2 * Nat.card (X × X) = L.length := by
    simp [L,Board.palette,two_mul,Nat.card_eq_fintype_card]
  intro x
  rw [p]
  exact ⟨List.idxOf_lt_length_iff.mpr (Board.source_mem r s x),
    List.idxOf_lt_length_iff.mpr (Board.target_mem r s x)⟩

theorem number_iff (f : X → X) :
    (number r s).test f ↔ ∀ x y, r (x,y) = s (f x,f y) := by
  letI := Fintype.ofFinite X
  exact forall_congr' fun x => forall_congr' fun y =>
    List.idxOf_inj (Board.source_mem r s (x,y)) (Board.target_mem r s (f x,f y))

def fixed (X : Type u) [Finite X] : Probe X :=
  number Prod.fst Prod.fst

theorem fixed_iff (f : X → X) : (fixed X).test f ↔ ∀ x, f x = x := by
  rw [fixed,number_iff]
  exact ⟨fun t x => (t x x).symm,fun t x _ => (t x).symm⟩

end Probe

end QIso.AxisLift

