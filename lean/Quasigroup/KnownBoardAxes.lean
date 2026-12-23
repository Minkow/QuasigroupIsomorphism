import Quasigroup.CarryPositions
import Quasigroup.ShearPlanInputs

/-! Index the stored list by its actual occurrences. Repeated axes remain distinct before grouping by characteristic. -/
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

def Index : List Axis.{u} → Type u
  | [] => PEmpty
  | _::l => Option (Index l)

instance indices (l : List Axis.{u}) : Fintype (Index l) := by
  induction l with
  | nil => exact (inferInstance : Fintype PEmpty)
  | cons _ _ ih =>
    rw [Index]
    infer_instance

def axes : ∀ l : List Axis.{u}, Index l → Axis.{u}
  | [], i => PEmpty.elim i
  | a::_, none => a
  | _::l, some i => axes l i

def read : ∀ l : List Axis.{u}, (space l).T → Changes (axes l)
  | [], _, i => PEmpty.elim i
  | _::_, g, none => g.2
  | _::l, g, some i => read l g.1 i

theorem read_one (l : List Axis.{u}) : read l 1 = 1 := by
  induction l with
  | nil => exact funext fun i => PEmpty.elim i
  | cons a l ih =>
    funext i
    change Option (Index l) at i
    cases i with
    | none => rfl
    | some j => exact congrFun ih j

theorem read_mul (l : List Axis.{u}) (g h : (space l).T) :
    read l (g*h) = read l g * read l h := by
  induction l with
  | nil => exact funext fun i => PEmpty.elim i
  | cons a l ih =>
    funext i
    change Option (Index l) at i
    cases i with
    | none => rfl
    | some j => exact congrFun (ih g.1 h.1) j

def rowMap (l : List Axis.{u}) : (space l).T →* Changes (axes l) where
  toFun := read l
  map_one' := read_one l
  map_mul' := read_mul l

end QIso.KnownBoard

