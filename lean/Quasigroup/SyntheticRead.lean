import Quasigroup.SyntheticIndex

/-! Read every entry of addition or scalar multiplication by a unique projected point. Only affine points and directions are searched in the incidence predicate. -/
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

theorem translation_entry (o : Pt h) (u : U ≠ 0) (d : At o (evalAt o U) p)
    (j k : Pt h) :
    k ∈ candidates p.val o (evalAt o U) j ↔ act U j = k := by
  have v : Parallel p U := Parallel.from_one (i := o) d.line
  have a := ray_of_at p d
  have g : act U j ∈ candidates p.val o (evalAt o U) j :=
    (projects_iff a (act U)).mpr ⟨dilation U,rfl,fun x => .inr (ray_of_at p (v.at_point u x))⟩ j
  exact ⟨fun m => Extends.unique a (mem_filter.mp g).2 (mem_filter.mp m).2,
    fun r => r ▸ g⟩

theorem addition_entry (o : Pt h) (u : U ≠ 0) (d : At o (evalAt o U) p) (V : Vec h)
    (k : Pt h) :
    k ∈ candidates p.val o (evalAt o U) (evalAt o V) ↔ evalAt o (U+V) = k :=
  translation_entry o u d _ _

theorem nonzero_action (e : U ≠ 0) {A B : K h} (t : A • U = B • U) : A = B :=
  sub_eq_zero.mp (kill e (show (A-B) • U = 0 by rw [sub_smul,t,sub_self]))

theorem unit (o : Pt h) (p : Dir h) : (label o p (1:K h)).val = evalAt o (axis p) := by
  change evalAt o ((1:K h) • axis p) = _
  rw [one_smul]

theorem read_ray (o : Pt h) (p : Dir h) (A : K h) (z : A ≠ 0) (t : A ≠ 1) :
    Ray o.val (label o p 1).val (label o p A).val := by
  have n (L : K h) (e : L ≠ 0) : o ≠ (label o p L).val := by
    intro k
    have v := label_exact o p L
    rw [← k,position_self] at v
    exact e (nonzero_action (axis_ne p) (v.symm.trans (zero_smul _ _).symm))
  have r : (label o p 1).val ≠ (label o p A).val :=
    fun u => t ((label_bijective o p).1 (Subtype.ext u.symm))
  exact ⟨(apart_pts (n _ one_ne_zero)).symm,(apart_pts (n _ z)).symm,r,
    (dir_same (dir_at (label o p 1).property (n _ one_ne_zero))
      (dir_at (label o p A).property (n _ z))).swap.spin (apart_pts r)⟩

end Vec

end QIso.Geometry.Synthetic

