import Quasigroup.PointCodeLayer

/-! The complete source record depends on the retained axes with multiplicity. The support and the comparison board are obtained directly by recursion on that record. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

def Data (α : Type u) : List Axis.{u} → Type u
  | [] => PUnit
  | a::l => Data α l × Layer α a

def empty (α : Type u) : Data α [] := PUnit.unit

def extend (d : Data α l) (p : Layer α a) : Data α (a::l) := (d,p)

def used : {l : List Axis.{u}} → Data α l → Set α
  | [],_ => ∅
  | _::_,d => used d.1 ∪ (d.2.points : Set α)

def read : {l : List Axis.{u}} → Data α l → Perm α → Probe (Register l)
  | [],_,_ => Probe.fixed _
  | _::_,d,g => (read d.1 g).product (d.2.query g)

theorem depends (d : Data α l) {f g : Perm α} (e : Set.EqOn f g (used d)) :
    read d f = read d g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Data α l × Layer α a at d
    change Set.EqOn f g (used d.1 ∪ (d.2.points : Set α)) at e
    rw [read,read,ih d.1 (e.mono Set.subset_union_left),
      d.2.same (e.mono Set.subset_union_right)]

theorem fresh (d : Data α l) (p : Layer α a) (g : Perm α)
    (t : (space (a::l)).T) :
    (read (extend d p) g).test (evaluate (a::l) t) ↔
      (read d g).test (evaluate l t.1) ∧ (p.query g).test (t.2 : AddAut a.V) :=
  Probe.product_iff _ _ _ _

end QIso.PointCode

