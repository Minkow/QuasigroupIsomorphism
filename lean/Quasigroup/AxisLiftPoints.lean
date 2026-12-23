import Quasigroup.CarryAxes
import Quasigroup.CarryCover
import Quasigroup.LayerBoard

/-! The points of a witness test form a product with one factor per retained axis. The action is faithful even with repeated axes, and the empty product has a single point. -/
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

structure RegisterType where
  X : Type u
  [small : Finite X]
  [base : Nonempty X]

attribute [instance] RegisterType.small RegisterType.base

def points : List Axis.{u} → RegisterType.{u}
  | [] => ⟨PUnit⟩
  | a::t => ⟨(points t).X × a.V⟩

abbrev Register (l : List Axis.{u}) := (points l).X

def evaluate : ∀ l : List Axis.{u}, (space l).T → Register l → Register l
  | [],_,x => x
  | a::t,g,x => (evaluate t g.1 x.1,(g.2 : AddAut a.V) x.2)

theorem identity (l : List Axis.{u}) (x : Register l) : evaluate l 1 x = x := by
  induction l with
  | nil => rfl
  | cons a t ih => exact Prod.ext (ih x.1) rfl

theorem multiply (l : List Axis.{u}) (g h : (space l).T) (x : Register l) :
    evaluate l (g*h) x = evaluate l g (evaluate l h x) := by
  induction l with
  | nil => rfl
  | cons a t ih => exact Prod.ext (ih g.1 h.1 x.1) rfl

instance action (l : List Axis.{u}) : MulAction (space l).T (Register l) where
  smul := evaluate l
  one_smul := identity l
  mul_smul := multiply l

theorem faithful (l : List Axis.{u}) (g : (space l).T)
    (h : ∀ x, evaluate l g x = x) : g = 1 := by
  induction l with
  | nil => exact Subsingleton.elim (α := PUnit.{u+1}) _ _
  | cons a t ih =>
    refine Prod.ext (ih g.1 (fun x => congrArg Prod.fst (h (x,(0 : a.V))))) ?_
    obtain ⟨x⟩ := (points t).base
    exact AddEquiv.ext (fun y => congrArg Prod.snd (h (x,y)))

end QIso.AxisLift

