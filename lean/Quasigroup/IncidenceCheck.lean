import Quasigroup.IncidenceTable

/-! A direct incidence check on the computed coordinate pairs, with the original finite labels used for scalars and affine vectors. -/
set_option autoImplicit false
namespace QIso.Geometry.Incidence
universe u
variable {X : Type u} [DecidableEq X]

namespace Board
variable (T : Board X)

def combine (o e a b : X) (x y : X × X) : Option (X × X) := do
  let a₁ ← T.times o e a x.1
  let a₂ ← T.times o e a x.2
  let b₁ ← T.times o e b y.1
  let b₂ ← T.times o e b y.2
  let r ← T.plus o a₁ b₁
  let s ← T.plus o a₂ b₂
  return (r,s)

def test (o e : X) (x y z : X × X) :=
  let L := T.field o e
  L.any fun a => L.any fun b => T.combine o e a b x y == some z

def contains (o e x y z : X) : Bool :=
  match T.repr o e x, T.repr o e y, T.repr o e z with
  | some u, some v, some w => T.test o e u v w
  | _, _, _ => false

end Board

def verify (E : Data X) (x y z : X) : Bool :=
  match E.start with
  | none => false
  | some T =>
    match T.base with
    | none => false
    | some (o,e) => T.contains o e x y z

end QIso.Geometry.Incidence

