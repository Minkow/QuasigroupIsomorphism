import Quasigroup.InsideList
import Quasigroup.SolubleColors

/-! A family of bijections parametrized by a possibly empty coset. Quotients are taken only after choosing a representative of a nonempty answer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}

abbrev Has (s : State G) (g : G) := (reply s).denotes g

structure Motion (s : State G) (X : Type v) (Y : Type w) where
  act : ∀ g, Has s g → X ≃ Y
  triple : ∀ {a b c d : G} (u : Has s a) (v : Has s b) (w : Has s c)
    (t : Has s d), a*b⁻¹*c = d → ∀ x y : X, act c w x = act b v y → act d t x = act a u y

def Square (R : X → Y → Prop) :=
  ∀ ⦃x x' y y'⦄, R x y → R x' y → R x' y' → R x y'

namespace Motion
variable (F : Motion (some (r,L)) X Y)

theorem base (r : G) (L : List G) : Has (some (r,L)) r :=
  mem_coset.mpr ⟨1,(groupOf L).one_mem,mul_one _⟩

theorem move (r : G) (g : groupOf L) : Has (some (r,L)) (r*g.val) :=
  mem_coset.mpr ⟨_,g.property,rfl⟩

def front : X ≃ Y := F.act r (base r L)

def slope : groupOf L →* Perm X where
  toFun g := (F.act (r*g.val) (move r g)).trans F.front.symm
  map_one' := by
    ext x
    apply F.front.injective
    simp [front]
  map_mul' g h := by
    ext x
    apply F.front.injective
    simp only [trans_apply,Perm.mul_apply,apply_symm_apply]
    exact F.triple (move r g) (base r L) (move r h) (move r (g*h))
      (by simp [mul_assoc]) x _ (F.front.apply_symm_apply _).symm

theorem slope_act (g : groupOf L) (x : X) :
    F.front (F.slope g x) = F.act (r*g.val) (move r g) x := F.front.apply_symm_apply _

def action : MulAction (groupOf L) X := MulAction.compHom X F.slope

end Motion

end QIso.Sweep

