import Quasigroup.OriginalDirections
import Quasigroup.ProjectiveAxioms

/-! Remove loops and take one point for each nonloop direction.
The representatives realize the same closure and line tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {x y z : X}

@[ext] structure Dot (R : Rank X) where
  val : Set X
  realized : ∃ x, ¬R.Has ∅ x ∧ R.direction ∅ x = val

namespace Dot
instance : DecidableEq R.Dot := Classical.typeDecidableEq _

def repr (a : R.Dot) := a.realized.choose

theorem live (a : R.Dot) : ¬R.Has ∅ a.repr := a.realized.choose_spec.1

theorem exact_label (a : R.Dot) : R.direction ∅ a.repr = a.val := a.realized.choose_spec.2

theorem val_inj : Function.Injective (val (R := R)) := fun _ _ => Dot.ext

theorem repr_inj : Function.Injective (repr (R := R)) := by
  intro a b e
  apply val_inj
  rw [← a.exact_label,← b.exact_label,e]

instance [Finite X] : Fintype R.Dot :=
  letI : Finite R.Dot := Finite.of_injective _ repr_inj
  Fintype.ofFinite _

end Dot

def dot (R : Rank X) (x : X) (h : ¬R.Has ∅ x) : R.Dot :=
  ⟨R.direction ∅ x,x,h,rfl⟩

theorem dot_link (R : Rank X) (h : ¬R.Has ∅ x) : R.Link ∅ x (R.dot x h).repr :=
  direction_iff.mp (R.dot x h).exact_label.symm

def simpleRank (R : Rank X) : Rank R.Dot := R.pull Dot.repr

@[simp] theorem simple_has (S : Finset R.Dot) (a : R.Dot) :
    R.simpleRank.Has S a ↔ R.Has (S.image Dot.repr) a.repr := by
  simp only [Has,simpleRank,pull,image_insert]

theorem simple_live (R : Rank X) (a : R.Dot) : ¬ R.simpleRank.Has ∅ a := by
  rw [simple_has,image_empty]
  exact a.live

theorem simple_unique (R : Rank X) (a b : R.Dot) (h : R.simpleRank.Has {a} b) : a = b := by
  rw [simple_has,image_singleton] at h
  apply Dot.val_inj
  rw [← a.exact_label,← b.exact_label]
  exact direction_iff.mpr (parallel_of_dep h b.live).symm.toLink

theorem simple_apart (R : Rank X) {a b : R.Dot} (ne : a ≠ b) :
    R.Apart ∅ a.repr b.repr := by
  refine ⟨a.live,fun e => ne (R.simple_unique _ _ ?_)⟩
  rwa [simple_has,image_singleton]

theorem simple_interior (R : Rank X) {a b : R.Dot} (m : R.Interior ∅ a.repr b.repr z) :
    R.simpleRank.Interior ∅ a b (R.dot z m.third) := by
  have e := R.dot_link m.third
  constructor
  · rw [simple_has,image_insert,image_insert,image_empty]
    exact (e.point _).mp m.on
  · rw [simple_has,image_insert,image_empty]
    exact mt (e.point _).mpr m.first
  · rw [simple_has,image_insert,image_empty]
    exact mt (e.point _).mpr m.second

end QIso.Geometry.Rank
