import Mathlib.Data.List.Basic

/-! Incidence-only operations on finite labels. All functions return on arbitrary input. The correctness statements for genuine projective spaces are separate. -/
set_option autoImplicit false
namespace QIso.Geometry.Incidence
universe u
variable {X : Type u} [DecidableEq X]

structure Data (X : Type u) where
  points : List X
  line : X → X → X → Bool

structure Board (X : Type u) where
  affine : List X
  ideal : List X
  line : X → X → X → Bool

namespace Data
variable (E : Data X)

def join (S : List X) (x : X) :=
  E.points.filter fun y => S.any fun z => E.line x z y

def update (S : List X) (x : X) :=
  let T := E.join S x
  if E.points.all (fun y => T.contains y) then S else T

def make (x : X) : Board X :=
  let H := E.points.foldl E.update [x]
  ⟨E.points.filter (fun y => !H.contains y),H,E.line⟩

def start : Option (Board X) := E.points.head?.map E.make

end Data
namespace Board
variable (E : Board X)

def dir (i j : X) := E.ideal.find? (E.line i j)

def off (c i b j : X) : Option X := do
  let p ← E.dir i j
  E.affine.find? fun z => E.line j c z && E.line b p z

def central (c i b j : X) : Option X := do
  if j = c then return j
  if !E.line i c j then return ← E.off c i b j
  let k ← E.affine.find? (fun y => !E.line i c y)
  let u ← E.off c i b k
  E.off c k u j

def plus (o i j : X) : Option X := do
  if i = o then return j
  let p ← E.dir o i
  E.central p o i j

def times (o e a j : X) : Option X := do
  if a = o then return o
  if a = e then return j
  E.central o e a j

def axis (o p : X) := E.affine.find? fun x => x != o && E.line o p x

def repr (o e x : X) : Option (X × X) :=
  if E.affine.contains x then some (e,x) else (E.axis o x).map (fun z => (o,z))

def field (o e : X) := E.affine.filter (E.line o e)

def base : Option (X × X) := do
  let o ← E.affine.head?
  let e ← E.affine.find? (fun y => y != o)
  return (o,e)

end Board

end QIso.Geometry.Incidence

