import Quasigroup.IncidenceArithmetic

/-! The computed homogeneous representative may depend on the order of the input. It is always a nonzero multiple of the abstract representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Incidence
open Synthetic Finset
variable {P : Space} {a b c x y z : P.X} {h : Horizon P}
  {i j k o i' j' k' : Pt h} {p q : Dir h}
  {E : Data P.X} {T : Board P.X}

open Synthetic.Vec
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 660000
variable {U V : Vec h} {A B : K h}

namespace Frame
variable (b : Frame h)

def encode (w : Ambient h) : P.X × P.X := ((b.num w.1).val,(b.vec w.2).val)

theorem encode_inj : Function.Injective b.encode := by
  intro w y e
  exact Prod.ext (b.num_inj (Subtype.ext (congrArg Prod.fst e)))
    (b.vec_inj (Subtype.ext (congrArg Prod.snd e)))

theorem finite_value (i : Pt h) : b.encode (finitePoint b.o i) = (b.e.val,i.val) := by
  simp [encode,finitePoint,vec,eval_position]

theorem ideal_value (p : Dir h) (i : Pt h) (d : At b.o i p) :
    ∃ A : K h, A ≠ 0 ∧ b.encode (A • idealPoint p) = (b.o.val,i.val) := by
  obtain ⟨A,y⟩ := (radial b.o).mp d.line
  have t : A ≠ 0 := by
    rintro rfl
    rw [zero_smul] at y
    exact d.ne ((position b.o).injective ((position_self b.o).trans y))
  refine ⟨A,t,?_⟩
  change ((b.num (A*0)).val,(b.vec (A • axis p)).val) = _
  rw [mul_zero,b.zero,y,vec,eval_position]

theorem reads_repr (g : Ready h T) (x : P.X) :
    ∃ A : K h, A ≠ 0 ∧ T.repr b.o.val b.e.val x = some (b.encode (A • hom b.o x)) := by
  rcases cases_point h x with ⟨i,rfl⟩|⟨p,rfl⟩
  · exact ⟨1,one_ne_zero,by simp [Board.repr,g.aff_mem i,b.finite_value]⟩
  obtain ⟨i,w,q⟩ := g.axis b.o p
  obtain ⟨A,n,y⟩ := b.ideal_value p i q
  refine ⟨A,n,?_⟩
  have m : p.val ∉ T.affine := fun a => (g.aff _).mp a p.property
  simp [Board.repr,m,w,y]

end Frame

end QIso.Geometry.Incidence

