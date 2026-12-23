import Quasigroup.IncidenceOrigin

/-! The incidence scans perform vector addition and scalar action on the original labels, for an arbitrary affine origin and unit. -/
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

theorem ray (z : A ≠ 0) (t : A ≠ 1) : Ray b.o.val b.e (b.num A) := by
  obtain ⟨p,u⟩ := end_of b.ne
  have n : b.o ≠ b.num A := by rw [← b.zero]; exact b.num_inj.ne z.symm
  have m : b.e ≠ b.num A := by rw [← b.one]; exact b.num_inj.ne t.symm
  exact ⟨(apart_pts b.ne).symm,(apart_pts n).symm,m,
    (dir_same u (dir_at (b.num_line u A) n)).swap.spin (apart_pts m)⟩

theorem reads (z : A ≠ 0) (t : A ≠ 1) (U : Vec h) :
    b.vec (A • U) ∈ candidates b.o.val b.e (b.num A) (b.vec U) := by
  have r := b.ray z t
  obtain ⟨F,d,y,w⟩ := projective_motion r
  have c := ((w b.o).resolve_right fun e => e.left rfl).2
  have k : scalar d = A := by
    apply b.num_inj
    have m := at_center d c b.unit
    have u : evalAt b.o b.unit = b.e := eval_position _ _
    rw [u] at m
    exact m.trans y
  have e : b.vec (A • U) = F (b.vec U) := by rw [← k]; exact at_center d c U
  rw [e]
  exact (projects_iff r F).mpr ⟨d,y,w⟩ _

variable (g : Ready h T)
include g

theorem add (U V : Vec h) :
    T.plus b.o.val (b.vec U).val (b.vec V).val = some (b.vec (U+V)).val := by
  by_cases n : U = 0
  · subst U
    simp [Board.plus]
  have m : b.o ≠ b.vec U := by rw [← b.origin]; exact b.vec_inj.ne (Ne.symm n)
  obtain ⟨p,d⟩ := end_of m
  have r := ray_of_at p d
  have c := (addition_entry b.o n d V (b.vec (U+V))).mpr rfl
  have e : b.o.val ≠ (b.vec U).val := apart_pts m
  unfold Board.plus
  rw [if_neg e.symm,g.dir d]
  exact g.central r c

theorem smul (A : K h) (U : Vec h) :
    T.times b.o.val b.e.val (b.num A).val (b.vec U).val = some (b.vec (A • U)).val := by
  by_cases z : A = 0
  · subst A
    simp [Board.times]
  by_cases t : A = 1
  · subst A
    simp [Board.times,apart_pts b.ne.symm]
  have x : b.num A ≠ b.o := by rw [← b.zero]; exact b.num_inj.ne z
  have y : b.num A ≠ b.e := by rw [← b.one]; exact b.num_inj.ne t
  unfold Board.times
  rw [if_neg (apart_pts x),if_neg (apart_pts y)]
  exact g.central (b.ray z t) (b.reads z t U)

theorem field_add (A B : K h) :
    T.plus b.o.val (b.num A).val (b.num B).val = some (b.num (A+B)).val := by
  rw [num,num,num,add_smul]
  exact b.add g _ _

theorem field_mul (A B : K h) :
    T.times b.o.val b.e.val (b.num A).val (b.num B).val = some (b.num (A*B)).val := by
  change _ = some (b.vec ((A*B) • b.unit)).val
  rw [mul_smul]
  exact b.smul g _ _

end Frame

end QIso.Geometry.Incidence

