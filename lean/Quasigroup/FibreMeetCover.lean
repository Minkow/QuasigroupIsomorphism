import Quasigroup.FibreMeetProbe
import Quasigroup.WideBoardModel

/-! Two independent copies of a joint group have a cover on the concatenated list. Both coordinates remain in the original joint group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeet
open Short Schreier Glue Equiv Carry AxisLift Factors
universe u
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 350000

variable {l m : List Axis.{u}}
variable (E : Cover G (space l).T)

abbrev Raw (G : Type u) (l : List Axis.{u}) := (G × G) × (space (l++l)).T
def takeL (G : Type u) [Group G] (l : List Axis.{u}) : Raw G l →* G × (space l).T :=
  ((MonoidHom.fst G G).comp (MonoidHom.fst _ _)).prod
    ((MonoidHom.fst _ _).comp ((splitT l l).toMonoidHom.comp (MonoidHom.snd _ _)))

def takeR (G : Type u) [Group G] (l : List Axis.{u}) : Raw G l →* G × (space l).T :=
  ((MonoidHom.snd G G).comp (MonoidHom.fst _ _)).prod
    ((MonoidHom.snd _ _).comp ((splitT l l).toMonoidHom.comp (MonoidHom.snd _ _)))

def square : Cover (G × G) (space (l++l)).T where
  joint := E.joint.comap (takeL G l) ⊓ E.joint.comap (takeR G l)
  full g := by
    obtain ⟨x,hx⟩ := E.full g.1
    obtain ⟨y,hy⟩ := E.full g.2
    let z := (splitT l l).symm (x,y)
    refine ⟨z,?_⟩
    change (g.1,(splitT l l z).1) ∈ E.joint ∧ (g.2,(splitT l l z).2) ∈ E.joint
    rw [show splitT l l z = (x,y) from (splitT l l).apply_symm_apply _]
    exact ⟨hx,hy⟩

def left : (square E).joint →* E.joint :=
  ((takeL G l).comp (square E).joint.subtype).codRestrict _ fun x => x.property.1

def right : (square E).joint →* E.joint :=
  ((takeR G l).comp (square E).joint.subtype).codRestrict _ fun x => x.property.2

theorem separate : Function.Injective ((left E).prod (right E)) := by
  intro x y eq
  have p : left E x = left E y := congrArg Prod.fst eq
  have q : right E x = right E y := congrArg Prod.snd eq
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ ?_) ((splitT l l).injective (Prod.ext ?_ ?_))
  · exact congrArg E.point p
  · exact congrArg E.point q
  · exact congrArg E.matrices p
  · exact congrArg E.matrices q

end QIso.FibreMeet

