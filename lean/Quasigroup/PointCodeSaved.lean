import Quasigroup.PointCodeData
import Quasigroup.CarryCertified

/-! The register is explicit data. Existence of a covering group is used only to certify the fixed Boolean tables stored in the register. -/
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

open Factors
variable [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
    {o : Sheet H K} {v : Sheet H' K'} {d : Data α l} {b : ℝ} {k n : ℕ}

structure Saved (o : Sheet H K) (d : Data α l) (b : ℝ) : Prop where
  localizes : used d ⊆ ↑H.S
  run : ∀ a : Hit o, ∃ D : Cover a.group (space l).T, Cap D.silent b ∧
    ∀ (g : a.group) t, (g,t) ∈ D.joint ↔ (read d g.val).test (evaluate l t)

structure Record (o : Sheet H K) (l : List Axis.{u}) (b : ℝ) where
  data : Data α l
  good : Saved o data b

namespace Saved
omit [Fintype α]

theorem forget (s : Saved o d b) : Certified o l b := by
  intro a
  obtain ⟨D,h,q⟩ := s.run a
  exact ⟨D,h,fun g => read d g.val,q⟩

theorem seed (h : Certified o [] b) : Saved o (empty α) b := by
  refine ⟨Set.empty_subset _,fun a => ?_⟩
  obtain ⟨D,cap,_⟩ := h a
  refine ⟨D,cap,fun g t => ?_⟩
  obtain ⟨x,r⟩ := D.full g
  have e : x = t := Subsingleton.elim (α := PUnit.{u+1}) _ _
  exact iff_of_true (e ▸ r) ((Probe.fixed_iff _).mpr (fun _ => rfl))

theorem restrict (s : Saved o d b) (old : H.S ⊆ H'.S)
    (sub : v.data.read.accepts ⊆ o.data.read.accepts)
    (ok : ∀ (a : Hit o) (y : Hit v), Cap (a.prev y sub).ker b) :
    Saved v d b := by
  refine ⟨s.localizes.trans (Finset.coe_subset.mpr old),fun y => ?_⟩
  have live := sub y.base
  cases e : o.data.out with
  | none =>
    obtain ⟨_,⟨_,m,_⟩,_⟩ := live
    simp [e] at m
  | some p =>
    let a : Hit o := ⟨p.1,p.2,e⟩
    obtain ⟨D,u,q⟩ := s.run a
    refine ⟨D.pull (a.prev y sub),D.pull_cap _ u (ok a y),fun g t => ?_⟩
    have k : read d (a.prev y sub g).val = read d g.val :=
      depends d (fun x m => a.prev_eq y sub g x (s.localizes m))
    rw [← k]
    exact q _ t

theorem same {v : Sheet H K} (s : Saved o d b)
    (sub : v.data.read.accepts ⊆ o.data.read.accepts) : Saved v d b := by
  apply s.restrict (Finset.Subset.refl _) sub
  intro a y
  have one (x : (a.prev y sub).ker) : x = 1 := by
    refine Subtype.ext (Subtype.ext (y.unique x.val.property y.group.one_mem ?_))
    exact fun _ i => a.prev_fixed y sub x _ i
  haveI : Subsingleton (a.prev y sub).ker :=
    ⟨fun x y => (one x).trans (one y).symm⟩
  exact Cap.soluble

end Saved

theorem Saved.named (ambient : Fintype.card α ≤ n) (positive : 0 < k)
    (s : Saved o d ((k:ℝ)*Real.logb 2 n)) (sub : v.data.read.accepts ⊆ o.data.read.accepts)
    (u : Named H v) : Saved v d ((k:ℝ)*Real.logb 2 n) :=
  s.restrict u.old sub fun a y => a.named_bound y sub u ambient positive

end QIso.PointCode

