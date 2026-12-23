import Quasigroup.AxisLiftProbe

/-! A conjunction of old and new conditions is a single comparison. Nonemptiness of both factors is used in the backwards implication. -/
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

namespace Probe
variable {X Y : Type u} [Finite X] [Finite Y] (p : Probe X) (q : Probe Y)

def product : Probe (X × Y) :=
  number (fun x => (p.left (x.1.1,x.2.1),q.left (x.1.2,x.2.2)))
    (fun x => (p.right (x.1.1,x.2.1),q.right (x.1.2,x.2.2)))

theorem product_iff [Nonempty X] [Nonempty Y] (f : X → X) (g : Y → Y) :
    (p.product q).test (Prod.map f g) ↔ p.test f ∧ q.test g := by
  rw [product,number_iff]
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  constructor
  · intro h
    exact ⟨fun u v => (Prod.mk.inj (h (u,y) (v,y))).1,
      fun u v => (Prod.mk.inj (h (x,u) (x,v))).2⟩
  rintro ⟨h,k⟩ u v
  exact Prod.ext (h u.1 v.1) (k u.2 v.2)

end Probe

def Encoded (E : Cover G (space l).T) :=
  ∃ q : G → Probe (Register l), ∀ g t, (g,t) ∈ E.joint ↔ (q g).test (evaluate l t)

def Single (E : Cover G (AddAut a.V)) :=
  ∃ q : G → Probe a.V, ∀ (g : G) (t : AddAut a.V), (g,t) ∈ E.joint ↔ (q g).test t

end QIso.AxisLift

