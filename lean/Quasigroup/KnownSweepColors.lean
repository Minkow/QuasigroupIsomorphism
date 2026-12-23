import Quasigroup.KnownBoardOutput
import Quasigroup.SweepSelect

/-! A rectangular relation is equality of two explicitly defined colors. Including the point itself forbids a spurious match between an empty row and an empty column. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownSweep
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Sweep KnownBoard Glue
variable {X Y : Type u} {s : State (Perm α)} {r : Perm α} {L : List (Perm α)}

variable (R : X → Y → Prop)

def row (x : X) : Set X := insert x {w | ∃ y, R x y ∧ R w y}

def column (y : Y) : Set X := {w | R w y}

theorem square (q : Square R) (x : X) (y : Y) : R x y ↔ row R x = column R y := by
  constructor
  · intro h
    ext w
    constructor
    · rintro (rfl|⟨v,xv,wv⟩)
      · exact h
      exact q wv xv h
    intro z
    exact Or.inr ⟨y,h,z⟩
  intro h
  have v : x ∈ row R x := Set.mem_insert _ _
  rw [h] at v
  exact v

theorem permBase [Fintype α] (L : List (Perm α)) :
    Sims.Base (⊤ : Subgroup (groupOf L)) (Finset.univ.toList (α := α)) := by
  intro g _ fix
  exact Subtype.ext (Equiv.ext fun x => fix x (by simp))

end QIso.KnownSweep

