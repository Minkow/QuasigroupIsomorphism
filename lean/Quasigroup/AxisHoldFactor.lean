import Quasigroup.AxisHoldBlock

/-! Both maps of a good split frame factor through the main summand. This identifies the retraction as well as the embedded vectors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisHold
open Matrix Glue.Frame Module AxisFrame SmallIndex
universe u v w t s
variable {K : Type v} [Field K] {I : Type w}
    {N : Type t} [Fintype N] [DecidableEq N] {J : Type s} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000

variable {P : Subgroup (SpecialLinearGroup N K)} (B : Block P)

variable (y : Pair K (I → K) (N → K)) (h : Good (A B) (C B) y)

include h
theorem first (x : I → K) : (main B).left ((main B).right (y.1 x)) = y.1 x := by
  obtain ⟨a,e⟩ := h.into x
  rw [←e,(main B).eval]

theorem second (x : N → K) : y.2 ((main B).left ((main B).right x)) = y.2 x := by
  obtain ⟨⟨a,b⟩,rfl⟩ := B.e.surjective x
  rw [read]
  have e : y.2 (B.e (0,b)) = 0 := h.kills _ ⟨b,rfl⟩
  change y.2 (B.e (a,0)) = _
  rw [show (a,b) = (a,0) + (0,b) from by simp,
    map_add,map_add,e,add_zero]

def inner (h : Good (A B) (C B) y) : Split K I B.M where
  pair := ((main B).right.comp y.1,y.2.comp (main B).left)
  valid := by
    apply LinearMap.ext
    intro x
    change y.2 ((main B).left ((main B).right (y.1 x))) = x
    rw [first B y h,h.left.eval]

theorem both : ((main B).nest (inner B y h)).pair = y :=
  Prod.ext (LinearMap.ext (first B y h)) (LinearMap.ext (second B y h))

end QIso.AxisHold

