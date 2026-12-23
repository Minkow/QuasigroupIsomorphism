import Quasigroup.WittSymmetry
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The diagonal adjustment has an additive obstruction. Its target is the scalar group modulo the image of one minus star. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

namespace Symmetry
variable (B : Form K X)
variable [Nontrivial X]

def boundary : K →+ K := AddMonoidHom.id K - (structureOf B).star
abbrev values := (boundary B).range

theorem cross_zero (x y : X) : QuotientAddGroup.mk' (values B) (B x y+B y x) = 0 := by
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  exact AddMonoidHom.mem_range.mpr ⟨B x y,(cross B x y).symm⟩

def obstruction : X →+ (K ⧸ values B) :=
  AddMonoidHom.mk' (fun x => QuotientAddGroup.mk' (values B) (B x x)) (by
    intro x y
    have a : B (x+y) (x+y) = B x x + B y y + (B x y+B y x) := by
      rw [B.add_left,B.add,B.add]
      abel
    dsimp only
    rw [a,map_add,cross_zero,add_zero,map_add])

theorem adjust (x : X) (h : obstruction B x = 0) :
    ∃ t, B x x + t - (structureOf B).star t = 0 := by
  obtain ⟨t,u⟩ := AddMonoidHom.mem_range.mp ((QuotientAddGroup.eq_zero_iff _).mp h)
  refine ⟨-t,?_⟩
  change t - (structureOf B).star t = B x x at u
  rw [←u,map_neg]
  abel

def ordinary (h : ∀ x, obstruction B x = 0) : Model K X where
  s := structureOf B
  B := B
  q := 0
  marked := false
  twist := rfl
  sign := (neg_neg _).symm
  plain _ := ⟨rfl,fun x => adjust B x (h x)⟩
  extra e := by contradiction

def refined (q : X → K) (sq : ∀ (a : K) x, q (a•x) = a*a*q x)
    (pol : ∀ x y, q (x+y) = q x+q y+B x y) : Model K X where
  s := structureOf B
  B := B
  q := q
  marked := true
  twist := rfl
  sign := (neg_neg _).symm
  plain e := by contradiction
  extra _ := by
    refine ⟨skew B (fun x y => ?_),sq,pol⟩
    exact add_left_cancel (a := q x + q y) (by rw [←pol,add_comm x y,pol,add_comm (q y)])

end Symmetry

end QIso.Polar

