import Quasigroup.PlotRestrict

/-! A componentwise change of variables on a shape acts on the graph functions by conjugation and descends to the shape with one slot deleted. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}

inductive Move : Shape.{u} → Shape.{u} → Type (u+1) where
  | nil : Move [] []
  | cons {B C : Block.{u}} {s t : Shape.{u}} :
      (B.V ≃+ C.V) → Move s t → Move (B::s) (C::t)

namespace Move
variable {t : Shape.{u}} {C : Block.{u}}

def act : {s t : Shape.{u}} → Move s t → Cell s ≃+ Cell t
  | _, _, nil => AddEquiv.refl _
  | _, _, cons d e => e.act.prodCongr d

@[simp] theorem act_join (e : Move s t) (d : B.V ≃+ C.V) (x : Cell s) (y : B.V) :
    (cons d e).act (join x y) = join (e.act x) (d y) := rfl

def send : {s t : Shape.{u}} → Move s t → Chart s → Chart t
  | _, _, cons d e, .last L => .last (Sparse.push e.act d L)
  | _, _, cons _ e, .old g => .old (e.send g)

def descend : {s t : Shape.{u}} → (e : Move s t) → (g : Chart s) →
    Move g.domain (e.send g).domain
  | _, _, cons _ e, .last _ => e
  | _, _, cons d e, .old g => cons d (e.descend g)

theorem read (e : Move s t) (g : Chart s) (x : Cell s) :
    (e.send g).read (e.act x) = (e.descend g).act (g.read x) := by
  induction e with
  | nil => cases g
  | @cons B C s t d e ih =>
    cases g with
    | last L => rfl
    | old g =>
      change join ((e.send g).read (e.act (init B s x))) (d (along s B x).2) =
        join ((e.descend g).act (g.read (init B s x))) (d (along s B x).2)
      rw [ih]

theorem write (e : Move s t) (g : Chart s) (x : Cell g.domain) :
    (e.send g).write ((e.descend g).act x) = e.act (g.write x) := by
  induction e with
  | nil => cases g
  | @cons B C s t d e ih =>
    cases g with
    | last L =>
      change join (e.act x) (Sparse.push e.act d L (e.act x)) = join (e.act x) (d (L x))
      rw [Sparse.commute]
    | old g =>
      let z := init B g.domain x
      let y := (along g.domain B x).2
      change join ((e.send g).write ((e.descend g).act z)) (d y) =
        join (e.act (g.write z)) (d y)
      rw [ih]

end Move

end QIso.Plot

