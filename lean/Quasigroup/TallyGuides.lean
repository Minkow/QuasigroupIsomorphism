import Quasigroup.TallyRelease

/-! Obtain each child from the measured computation itself. The old view supplies the logical invariant, and equality of the two sheet values identifies the views. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
variable (b : Setup α n z s) (V : View (pos H (p::L)) Q)
variable {l : List Axis.{u}} (ok : Certified V.sheet l (price n z)) (room : volume l ≤ 2*s.d)

def copy (v : View D Q) (o : Sheet D.stage v.stage) (e : o = v.sheet) : View D Q :=
  {v with sheet := o,exact := fun g => by rw [e]; exact v.exact g}

omit [Fintype α] in
theorem copy_eq (v : View D Q) (o : Sheet D.stage v.stage) (e : o = v.sheet) :
    copy v o e = v := by
  cases e
  rfl

variable {I : Type v} {A : Finset H.Orbits} {B : Finset V.stage.Orbits} {a : Ink α}
  (d : Guide H V.stage A B a I)

def named : Item (enlarged H (p::L) A) Q :=
  let r := d.measured V.sheet
  ⟨copy (V.guided d) r.value (d.measured_eq V.sheet),r.tries,r.log,0⟩

theorem erase_named : (named V d).value = V.guided d :=
  copy_eq _ _ (d.measured_eq V.sheet)

include b ok room in
theorem named_good (len : d.list.length ≤ n) :
    (named V d).Good s l n z := by
  obtain ⟨x,y,u⟩ := d.comparisons V.sheet b.ambient
  have m := x.trans (Nat.mul_le_mul_right n len)
  have q := y.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 2)
  refine ⟨?_,fun c h => ⟨u c h,d.groups V.sheet b ok room c h⟩⟩
  dsimp only [Item.charge,named,load]
  omega

end QIso.Follow.Tally

