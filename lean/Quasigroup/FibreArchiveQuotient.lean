import Quasigroup.FibreArchiveCover

/-! A new quotient adds lifts of its kernel generators to the old kernel list. Neither of the two right inverses has to preserve products. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArchive
open Short Schreier Glue Glue.Active Glue.Family
universe u
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 19000
namespace Cover
variable (p : Cover X Y)

variable (q : Y →* Z) (f : Z → Y) (h : ∀ z, q (f z) = z)
    (L : List Y) (e : groupOf L = q.ker)

def quotient : Cover X Z where
  U := p.U
  incl := p.incl
  inj := p.inj
  proj := q.comp p.proj
  up z := p.up (f z)
  right z := by rw [MonoidHom.comp_apply,p.right,h]
  keys := p.pull L
  kernel := by rw [p.generates,e]; rfl

theorem quotient_length : (p.quotient q f h L e).keys.length = L.length + p.keys.length :=
  p.length L

end Cover

end QIso.FibreArchive

