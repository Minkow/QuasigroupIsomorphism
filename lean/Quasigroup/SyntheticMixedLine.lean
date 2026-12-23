import Quasigroup.SyntheticCoordinates
import Quasigroup.SyntheticHomogeneous

/-! An affine point and an ideal point give the two generators of an affine line in homogeneous coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

namespace Vec
variable {U V W : Vec h}
open Submodule
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 760000

def Test (o : Pt h) (a b c : P.X) :=
  On a b c ↔ hom o c ∈ span (K h) ({hom o a,hom o b} : Set (Ambient h))

theorem Test.swap (u : Test o a b c) : Test o b a c := by
  unfold Test at *
  rw [Set.pair_comm,← u]
  exact ⟨On.swap,On.swap⟩

theorem proportional : (∃ A : K h, A • axis p = axis q) ↔ p = q := by
  rw [← on_axis]
  refine ⟨fun y => y.unique (axis_par q) (axis_ne q),?_⟩
  rintro rfl
  exact axis_par _

theorem mixed_line (o i : Pt h) (p : Dir h) (c : P.X) : Test o i.val p.val c := by
  unfold Test
  rw [hom_affine,hom_ideal]
  rcases cases_point h c with ⟨j,rfl⟩|⟨q,rfl⟩
  · rw [hom_affine,parameter o]
    exact Coordinates.affine.symm
  rw [hom_ideal,horizon_iff]
  exact proportional.symm.trans Coordinates.infinity.symm

theorem endpoints (o : Pt h) (u : At i j p) :
    span (K h) ({finitePoint o i,finitePoint o j} : Set (Ambient h)) =
    span (K h) ({finitePoint o i,idealPoint p} : Set (Ambient h)) := by
  obtain ⟨a,e⟩ := (parameter o).mp u.line
  have n : a ≠ 0 := by
    rintro rfl
    rw [zero_smul,zero_add] at e
    exact u.ne ((position o).injective e)
  exact Coordinates.pair a n (Prod.ext (by change a*0+1=1; simp) e)

theorem affine_line (o : Pt h) (n : i ≠ j) (c : P.X) : Test o i.val j.val c := by
  obtain ⟨p,u⟩ := end_of n
  have z := mixed_line o i p c
  unfold Test at *
  rw [hom_affine,hom_ideal] at z
  rw [hom_affine,hom_affine,endpoints o u,← z]
  exact ⟨fun t => t.sub on_left u.line,fun t => t.sub on_left u⟩

end Vec

end QIso.Geometry.Synthetic

