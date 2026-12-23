import Quasigroup.KnownBoardAxes

/-! No coordinate is counted twice. The stored matrix group embeds in the product action and the tuple population is the product of the orders. -/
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

theorem faithful (l : List Axis.{u}) : Function.Injective (rowMap l) := by
  induction l with
  | nil => exact fun _ _ _ => Subsingleton.elim (α := PUnit) _ _
  | cons a l ih =>
    intro g h e
    apply Prod.ext
    · exact ih (funext fun i => congrFun e (some i))
    exact congrFun e none

def uncons (a : Axis.{u}) (l : List Axis.{u}) :
    Tuple (axes (a::l)) ≃ a.V × Tuple (axes l) where
  toFun x := (x none,fun i => x (some i))
  invFun x := fun
    | none => x.1
    | some i => x.2 i
  left_inv x := by
    funext i
    change Option (Index l) at i
    cases i <;> rfl
  right_inv _ := rfl

theorem volume (l : List Axis.{u}) : Nat.card (Tuple (axes l)) = Carry.orders l := by
  induction l with
  | nil =>
    letI : Unique (Tuple (axes ([] : List Axis.{u}))) :=
      ⟨⟨fun i => PEmpty.elim i⟩,fun _ => funext fun i => PEmpty.elim i⟩
    exact Nat.card_unique
  | cons a l ih =>
    rw [Nat.card_congr (uncons a l),Nat.card_prod,ih]
    rfl

theorem log (l : List Axis.{u}) :
    Real.logb 2 (Nat.card (Tuple (axes l))) = Carry.volume l := by
  rw [volume,Carry.log_orders]

end QIso.KnownBoard

