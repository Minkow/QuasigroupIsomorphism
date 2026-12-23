import Quasigroup.SparseNatural

/-! A shape is a list of finite additive alphabets in reverse coordinate order. Its cells are actual iterated products, including one point in arity zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t

structure Block where
  V : Type u
  group : AddCommGroup V
  finite : Fintype V

attribute [instance] Block.group Block.finite

abbrev Shape := List Block.{u}

def Cell : Shape.{u} → Type u
  | [] => PUnit
  | B::s => Cell s × B.V

instance group : (s : Shape.{u}) → AddCommGroup (Cell s)
  | [] => inferInstanceAs (AddCommGroup PUnit)
  | B::s =>
    letI := group s
    inferInstanceAs (AddCommGroup (Cell s × B.V))

instance finite : (s : Shape.{u}) → Fintype (Cell s)
  | [] => inferInstanceAs (Fintype PUnit)
  | B::s =>
    letI := finite s
    inferInstanceAs (Fintype (Cell s × B.V))

variable {s : Shape.{u}} {B : Block.{u}}
def along (s : Shape.{u}) (B : Block.{u}) : Cell (B::s) ≃+ Cell s × B.V :=
  AddEquiv.refl _

def init (B : Block.{u}) (s : Shape.{u}) : Cell (B::s) →+ Cell s :=
  AddMonoidHom.mk' (fun x => (along s B x).1) (fun _ _ => rfl)

def join (x : Cell s) (y : B.V) : Cell (B::s) := (x,y)

@[simp] theorem init_join (x : Cell s) (y : B.V) : init B s (join x y) = x := rfl

theorem by_parts {P : Cell (B::s) → Prop} (v : ∀ x y, P (join x y)) (z) : P z :=
  v (along s B z).1 (along s B z).2

theorem join_inj {x x' : Cell s} {y y' : B.V} :
    join x y = join x' y' ↔ x = x' ∧ y = y' := iff_of_eq (Prod.mk.injEq x y x' y')

theorem add (x x' : Cell s) (y y' : B.V) :
    join x y + join x' y' = join (x+x') (y+y') := rfl

theorem constant (z : Cell ([] : Shape.{u})) : z = 0 := by cases z; rfl

end QIso.Plot

