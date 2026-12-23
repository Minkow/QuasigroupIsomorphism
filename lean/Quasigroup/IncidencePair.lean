import Quasigroup.IncidenceRepresent
import Quasigroup.IncidenceCheck

/-! The pair calculation and the test over the selected field labels agree exactly with the operations on the homogeneous module. -/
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

variable (g : Ready h T)
include g

theorem combine (A B : K h) (X Y : Ambient h) :
    T.combine b.o.val b.e.val (b.num A).val (b.num B).val (b.encode X) (b.encode Y) =
      some (b.encode (A • X + B • Y)) := by
  unfold Board.combine encode
  simp only [b.field_mul g,b.smul g,Option.bind_eq_bind,Option.bind_some,b.field_add g,b.add g]
  rfl

theorem test (X Y Z : Ambient h) :
    T.test b.o.val b.e.val (b.encode X) (b.encode Y) (b.encode Z) = true ↔
      Z ∈ Submodule.span (K h) ({X,Y} : Set (Ambient h)) := by
  simp only [Board.test,List.any_eq_true,beq_iff_eq,Submodule.mem_span_pair]
  constructor
  · rintro ⟨a,u,d,v,e⟩
    obtain ⟨A,rfl⟩ := (b.field g _).mp u
    obtain ⟨B,rfl⟩ := (b.field g _).mp v
    rw [b.combine g] at e
    exact ⟨A,B,b.encode_inj (Option.some.inj e)⟩
  rintro ⟨A,B,rfl⟩
  exact ⟨_,(b.field g _).mpr ⟨A,rfl⟩,_,(b.field g _).mpr ⟨B,rfl⟩,b.combine g A B X Y⟩

end Frame

end QIso.Geometry.Incidence

