import Quasigroup.AxisLiftProfile

/-! A retained coordinate stores two Boolean tables and one column for each vector. Only the action on the saved points enters a later query. -/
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

structure Layer (α : Type u) (a : Axis.{u}) where
  points : Finset α
  flag : a.V → Bool
  tie : a.V → a.V → Bool
  row : α → a.V → Bool

namespace Layer
variable (u : Layer α a)

def color (g : Perm α) (x : a.V × a.V) :=
  (u.flag x.1, u.tie x.1 x.2, u.points.filter (fun y => u.row (g y) x.1))

def query (g : Perm α) : Probe a.V :=
  Probe.number (u.color 1) (u.color g)

theorem same {f g : Perm α} (e : Set.EqOn f g u.points) : u.query f = u.query g := by
  have q : u.color f = u.color g := by
    funext x
    unfold color
    exact congrArg (fun s => (u.flag x.1,u.tie x.1 x.2,s))
      (Finset.filter_congr fun y h => by rw [e h])
  rw [query,query,q]

theorem iff (g : Perm α) (h : AddAut a.V) :
    (u.query g).test h ↔
      (∀ x, u.flag x = u.flag (h x)) ∧
      (∀ x y, u.tie x y = u.tie (h x) (h y)) ∧
      ∀ y ∈ u.points, ∀ x, u.row y x = u.row (g y) (h x) := by
  rw [query,Probe.number_iff]
  constructor
  · intro k
    refine ⟨fun x => (Prod.mk.inj (k x x)).1,fun x y => (Prod.mk.inj
      (Prod.mk.inj (k x y)).2).1,?_⟩
    intro y m x
    have s := (Prod.mk.inj (Prod.mk.inj (k x x)).2).2
    have r := Finset.ext_iff.mp s y
    simp only [Finset.mem_filter,m,true_and,Perm.one_apply] at r
    exact Bool.eq_iff_iff.mpr r
  rintro ⟨f,t,k⟩ x y
  refine Prod.ext (f _) (Prod.ext (t _ _) ?_)
  exact Finset.filter_congr fun z m => by rw [Perm.one_apply,k z m]

end Layer

end QIso.PointCode

