import Quasigroup.FibreLinkMatrix

/-! Tag the two sides separately. Source records compare through a chosen outgoing arrow. Each target record is the translate of a source by a chosen incoming arrow. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
namespace Matrix.Anchors
variable {R : Matrix G I J} (a : R.Anchors)
def index : I ⊕ J → I := Sum.elim id a.row
def rep : I ⊕ J → G := Sum.elim (fun _ => 1) a.into

def relation : Records.Relation G (I ⊕ J) where
  allows x y g := a.paths (a.index x) (a.index y) (change (a.rep x) (a.rep y) g)
  ident x := by rw [change,one_mul,inv_mul_cancel]; exact a.refl _
  back := by
    intro x y g p
    have h := a.back p
    rw [show (change (a.rep x) (a.rep y) g)⁻¹ = change (a.rep y) (a.rep x) g⁻¹ by
      unfold change; group] at h
    exact h
  compose := by
    intro x y z g h p q
    have f := a.join p q
    rw [show change (a.rep y) (a.rep z) h * change (a.rep x) (a.rep y) g =
      change (a.rep x) (a.rep z) (h*g) by unfold change; group] at f
    exact f

theorem cross (i : I) (j : J) (g : G) :
    a.relation.allows (.inl i) (.inr j) g ↔ R.edge i j g := by
  change R.edge i (a.col (a.row j)) (a.out (a.row j)*((a.into j)⁻¹*(g*1))) ↔ _
  rw [mul_one]
  constructor
  · intro h
    have e := R.merge h (a.out_ok _) (a.in_ok _)
    rwa [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left] at e
  intro h
  simpa only [mul_assoc] using R.merge h (a.in_ok j) (a.out_ok _)

end Matrix.Anchors
end QIso.FibreLink

