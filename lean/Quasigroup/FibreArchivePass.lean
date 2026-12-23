import Quasigroup.FibreArchiveSource

/-! Both filtering operations restrict a subgroup and translate the endpoint. Neither operation grows the hidden kernel list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArchive
open Short Schreier Glue Glue.Active Glue.Family
universe u
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
open FibreDrive FibrePass
namespace Source
variable (p : Source D C)

def first (e : C.BasePass) : Source D e.next where
  B := p.B.below e.s.W
  r := p.shift e.s.r
  rows := p.below e.s.r e.s.W
  perm x := p.perm x.val
  base x := p.base x.val

def axis (e : C.UnaryPass) : Source D e.next where
  B := p.B.below e.s.W
  r := p.shift e.s.r
  rows := p.below e.s.r e.s.W
  perm x := p.perm x.val
  base x := p.base x.val

theorem first_length (e : C.BasePass) : (p.first e).B.keys.length = p.B.keys.length :=
  p.B.below_length _

theorem axis_length (e : C.UnaryPass) : (p.axis e).B.keys.length = p.B.keys.length :=
  p.B.below_length _

end Source

end QIso.FibreArchive

