import Quasigroup.PlotMove

/-! The groupoid of changes of coordinates on ordered products. Equality is detected by the action on the full set of cells, including the empty product. -/
set_option autoImplicit false
namespace QIso.Plot.Move
open Finset
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}

def refl : (s : Shape.{u}) → Move s s
  | [] => nil
  | _::s => cons (AddEquiv.refl _) (refl s)

def reverse : {s t : Shape.{u}} → Move s t → Move t s
  | _, _, nil => nil
  | _, _, cons b e => cons b.symm (reverse e)

def trans : {s t r : Shape.{u}} → Move s t → Move t r → Move s r
  | _,_,_, nil, nil => nil
  | _,_,_, cons b e, cons c f => cons (b.trans c) (trans e f)

theorem detect {e f : Move s t} (h : ∀ x, e.act x = f.act x) : e = f := by
  induction e with
  | nil => cases f; rfl
  | @cons B C s t b e ih =>
    cases f with
    | cons c f =>
      refine congrArg₂ cons (AddEquiv.ext (fun x => ?_)) (ih (fun x => ?_))
      · exact congrArg (fun u => (along t C u).2) (h (join 0 x))
      exact congrArg (init C t) (h (join x 0))

@[simp] theorem refl_apply (x : Cell s) : (refl s).act x = x := by
  induction s with
  | nil => rfl
  | cons B s ih =>
    refine by_parts (P := fun x => (refl (B::s)).act x = x) ?_ x
    intro a b
    exact congrArg (fun x => join x b) (ih a)

@[simp] theorem trans_apply (e : Move s t) (f : Move t r) (x : Cell s) :
    (e.trans f).act x = f.act (e.act x) := by
  induction e generalizing r with
  | nil => cases f; rfl
  | @cons B C s t b e ih =>
    cases f with
    | cons c f =>
      exact congrArg (fun u => join u (c (b (along s B x).2))) (ih f (init B s x))

@[simp] theorem reverse_apply (e : Move s t) (y : Cell t) :
    e.reverse.act y = e.act.symm y := by
  induction e with
  | nil => rfl
  | @cons B C s t b e ih =>
    exact congrArg (fun u => join u (b.symm (along t C y).2)) (ih (init C t y))

end QIso.Plot.Move

