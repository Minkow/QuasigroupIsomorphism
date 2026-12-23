import Quasigroup.SyntheticConjugation

/-! Every nonzero vector generates exactly its geometric direction over the new division ring. A centered dilatation supplies the scalar. -/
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

theorem scale_between (u : Parallel p U) (v : Parallel p V) (n : U ≠ 0) :
    ∃ A : K h, A • U = V := by
  by_cases t : V = 0
  · exact ⟨0,by rw [zero_smul,t]⟩
  by_cases y : U = V
  · exact ⟨1,by rw [one_smul,y]⟩
  obtain ⟨x,e⟩ := h.proper.2.2
  let o : Pt h := ⟨x,e⟩
  let i := evalAt o U
  let j := evalAt o V
  have a : At o i p := u.at_point n o
  have b : At o j p := v.at_point t o
  have r : i ≠ j := (evalAt o).injective.ne y
  have k : Ray o.val i j :=
    ⟨(apart_pts a.ne).symm,(apart_pts b.ne).symm,r,
      (dir_same a b).swap.spin (apart_pts r)⟩
  obtain ⟨F,d,w,z⟩ := projective_motion k
  have f := ((z o).resolve_right (fun l => l.left rfl)).2
  exact ⟨scalar d,(evalAt o).injective ((at_center d f U).trans w)⟩

def axis (p : Dir h) : Vec h := (exists_on p).choose

theorem axis_par (p : Dir h) : Parallel p (axis p) := (exists_on p).choose_spec.1

theorem axis_ne (p : Dir h) : axis p ≠ 0 := (exists_on p).choose_spec.2

theorem on_axis : Parallel p U ↔ ∃ A : K h, A • axis p = U := by
  refine ⟨fun u => scale_between (axis_par p) u (axis_ne p),?_⟩
  rintro ⟨A,rfl⟩
  exact scale A (axis_par p)

def position (o : Pt h) : Pt h ≃ Vec h := (evalAt o).symm

theorem position_eval (o : Pt h) (U : Vec h) : position o (evalAt o U) = U :=
  (evalAt o).symm_apply_apply _

theorem eval_position (o i : Pt h) : evalAt o (position o i) = i :=
  (evalAt o).apply_symm_apply _

@[simp] theorem position_self (o : Pt h) : position o o = 0 := position_eval o 0

end Vec

end QIso.Geometry.Synthetic

