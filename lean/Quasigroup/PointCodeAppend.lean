import Quasigroup.PointCodeAmbient
import Quasigroup.PointCodeSaved
import Quasigroup.CarryInitial

/-! Appending a joint coordinate changes the saved data only on the source side. An old test reads the current permutation directly on the old points, without a lift to any earlier presentation. -/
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

open Outline
variable {β δ W : Type u} [Add W] {P : Table β} {Q : Table α} {B : Profile Q W}
    {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {A : Profile P a.V} (p : Place A H H') (t : Place B K K')
    {v : Sheet H' K'} (y : Hit v)

open Factors
variable {l : List Axis.{u}} {d : Data δ l} {o : Sheet H K} {b : ℝ}

include p in
theorem inclusion : H.S ⊆ H'.S := by
  intro x h
  obtain ⟨u,_,rfl⟩ := p.root.symm.subset h
  exact p.mem _

theorem append (s : Saved o d b) (h : p.Proved t v)
    (sub : v.data.read.accepts ⊆ o.data.read.accepts)
    (cap : ∀ (x : Hit o) (y : Hit v) (D : Cover x.group (space l).T),
      Cap D.silent b → Cap (D.adjoin (x.prev y sub) (p.witness t y h)).silent b) :
    Saved v (extend d (material p)) b := by
  refine ⟨Set.union_subset (s.localizes.trans (Finset.coe_subset.mpr (inclusion p)))
    Set.Subset.rfl,fun y => ?_⟩
  obtain ⟨x⟩ := nonempty_hit _ _ (sub y.base)
  obtain ⟨D,u,q⟩ := s.run x
  refine ⟨D.adjoin (x.prev y sub) (p.witness t y h),cap x y D u,fun g z => ?_⟩
  rw [fresh]
  have e : read d (x.prev y sub g).val = read d g.val :=
    depends d (fun r m => x.prev_eq y sub g r (s.localizes m))
  rw [← e]
  exact (q _ _).and (compatible p t y h g z.2)

end QIso.PointCode

