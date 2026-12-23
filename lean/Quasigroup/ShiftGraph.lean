import Quasigroup.ShiftLabels
import Mathlib.Data.Finite.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-! Each auxiliary point consists of a valid signed relation
and a residue. A translation in the old layer fixes both entries. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Action
variable (P : Action G I A R)

def Test := {e : Eight I // delta P.L e = 0}

instance [Finite I] : Finite P.Test := inferInstanceAs (Finite (Subtype _))

def reindex (g : G) (e : P.Test) : P.Test := by
  refine ⟨mapEight (P.perm g) e.val,?_⟩
  obtain ⟨T,h⟩ := P.transport g
  exact relation_image _ _ _ h e.property

@[simp] theorem reindex_one (e : P.Test) : P.reindex 1 e = e := by
  apply Subtype.ext
  change mapEight (P.perm 1) e.val = e.val
  simp [mapEight,mapFour]

theorem reindex_mul (g h : G) (e : P.Test) :
    P.reindex (g*h) e = P.reindex g (P.reindex h e) := by
  apply Subtype.ext
  change mapEight (P.perm (g*h)) e.val = _
  rw [map_mul]
  rfl

theorem zero_offset : P.offset 1 = 0 := by
  funext i
  have e := P.compose 1 1 i
  simp at e
  exact e

theorem add_offset (g h : G) (e : P.Test) :
    delta (P.offset (g*h)) e.val =
      delta (P.offset h) e.val + delta (P.offset g) (P.reindex h e).val := by
  have eq : P.offset (g*h) = P.offset h + (fun i => P.offset g (P.perm h i)) :=
    funext (P.compose g h)
  rw [eq,delta_add]
  rfl

abbrev Axis := P.Test × R

def graphMove (g : G) (e : P.Axis) : P.Axis :=
  (P.reindex g e.1,e.2 + delta (P.offset g) e.1.val)

instance : MulAction G P.Axis where
  smul := P.graphMove
  one_smul e := by
    change P.graphMove 1 e = e
    simp [graphMove,P.zero_offset,delta,four]
  mul_smul g h e := by
    change P.graphMove (g*h) e = P.graphMove g (P.graphMove h e)
    simp only [graphMove,P.reindex_mul,P.add_offset,add_assoc]

theorem trivial {g : G} {a : A} (fix : P.perm g = 1) (t : P.offset g = imageRows P.L a)
    (e : P.Axis) : g • e = e := by
  have f : P.reindex g e.1 = e.1 := by
    apply Subtype.ext
    change mapEight (P.perm g) _ = _
    rw [fix]
    rfl
  change P.graphMove g e = e
  rw [graphMove,f,t,delta_eval,e.1.property,AddMonoidHom.zero_apply,add_zero]

theorem axis_count [Finite I] [Finite R] :
    Nat.card P.Axis ≤ (Nat.card I)^8 * Nat.card R := by
  have c : Nat.card P.Test ≤ Nat.card (Eight I) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Axis,Nat.card_prod]
  refine Nat.mul_le_mul_right _ (c.trans_eq ?_)
  simp only [Eight,Four,Nat.card_prod]
  simp only [show (8:ℕ) = (2+2)+(2+2) from rfl,pow_add,sq]

end Action
end QIso.Shifts
