import Quasigroup.IncidenceCentral
import Quasigroup.SyntheticOperations

/-! Any ordered pair of distinct affine points fixes an origin and a unit. The chosen field line is exactly the set of scalar multiples of the unit vector. -/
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

structure Frame (h : Horizon P) where
  o : Pt h
  e : Pt h
  ne : o ≠ e

namespace Ready
variable (g : Ready h T)
include g

theorem base : ∃ b : Frame h, T.base = some (b.o.val,b.e.val) := by
  obtain ⟨x,t⟩ := h.proper.2.2
  obtain ⟨p,s⟩ := h.proper.1
  have u : T.affine ≠ [] := List.ne_nil_of_mem ((g.aff x).mpr t)
  obtain ⟨a,k⟩ := Option.isSome_iff_exists.mp
    (show T.affine.head?.isSome by simp [u])
  let i : Pt h := ⟨a,(g.aff a).mp (List.mem_of_mem_head? k)⟩
  obtain ⟨j,n,_⟩ := third_pt i ⟨p,s⟩
  have y : (j.val != a) = true := by simpa using apart_pts n.symm
  obtain ⟨b,m⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    (show ∃ c ∈ T.affine, (c != a) = true from ⟨_,g.aff_mem j,y⟩))
  have r : b ≠ a := by simpa using List.find?_some m
  let w : Pt h := ⟨b,(g.aff b).mp (List.mem_of_find?_eq_some m)⟩
  refine ⟨⟨i,w,fun t => r (congrArg Subtype.val t.symm)⟩,?_⟩
  simp [Board.base,k,m,i,w]

end Ready

namespace Frame
variable (b : Frame h)

def vec (V : Vec h) : Pt h := evalAt b.o V
def unit : Vec h := position b.o b.e
def num (A : K h) : Pt h := b.vec (A • b.unit)

theorem unit_ne : b.unit ≠ 0 := fun t => b.ne ((position b.o).injective
  ((position_self b.o).trans t.symm))

theorem pos (V : Vec h) : position b.o (b.vec V) = V := position_eval _ _

theorem vec_inj : Function.Injective b.vec := (evalAt b.o).injective
theorem num_inj : Function.Injective b.num :=
  fun _ _ t => nonzero_action b.unit_ne (b.vec_inj t)

@[simp] theorem origin : b.vec 0 = b.o := rfl
@[simp] theorem zero : b.num 0 = b.o := by rw [num,zero_smul,origin]
@[simp] theorem one : b.num 1 = b.e := by
  rw [num,one_smul]
  exact eval_position _ _

theorem unit_dir (u : At b.o b.e p) : Parallel p b.unit := by
  have w := (difference b.o).mp u.line
  rw [position_self,sub_zero] at w
  exact w

theorem num_line (u : At b.o b.e p) (A : K h) : On b.o.val p.val (b.num A).val := by
  rw [difference b.o,num,b.pos,position_self,sub_zero]
  exact scale A (b.unit_dir u)

theorem field (g : Ready h T) (x : P.X) :
    x ∈ T.field b.o.val b.e.val ↔ ∃ A : K h, (b.num A).val = x := by
  obtain ⟨p,u⟩ := end_of b.ne
  rw [g.field u]
  constructor
  · rintro ⟨j,rfl,k⟩
    have y := (difference b.o).mp k
    rw [position_self,sub_zero] at y
    obtain ⟨A,e⟩ := scale_between (b.unit_dir u) y b.unit_ne
    exact ⟨A,congrArg Subtype.val (by rw [num,e,vec,eval_position])⟩
  rintro ⟨A,rfl⟩
  exact ⟨_,rfl,b.num_line u A⟩

end Frame

end QIso.Geometry.Incidence

