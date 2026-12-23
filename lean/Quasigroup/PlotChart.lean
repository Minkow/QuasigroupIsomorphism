import Quasigroup.PlotShape

/-! Delete one slot, or insert its predicted graph value. An earlier graph is extended by the identity on every subsequent slot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}

def pad {t : Shape.{u}} (B : Block.{u}) (L : Cell s →+ Cell t) :
    Cell (B::s) →+ Cell (B::t) :=
  AddMonoidHom.mk' (fun x => join (L (init B s x)) (along s B x).2) (by
    intro x y
    simp only [map_add,Prod.snd_add,add])

inductive Chart : Shape.{u} → Type (u+1) where
  | last {s : Shape.{u}} {B : Block.{u}} : (Cell s →+ B.V) → Chart (B::s)
  | old {s : Shape.{u}} {B : Block.{u}} : Chart s → Chart (B::s)

namespace Chart

def domain : {s : Shape.{u}} → Chart s → Shape.{u}
  | _ , @last t _ _ => t
  | _ , @old _ C g => C::g.domain

theorem lower (g : Chart s) : g.domain.length + 1 = s.length := by
  induction g with
  | last u => rfl
  | old g ih => simp only [domain,List.length_cons,ih]

def write : {s : Shape.{u}} → (g : Chart s) → Cell g.domain →+ Cell s
  | _, @last _ _ L => AddMonoidHom.mk' (fun x => join x (L x)) (by
      intro x y; simp only [map_add,add])
  | _, @old _ C g => pad C g.write

def read : {s : Shape.{u}} → (g : Chart s) → Cell s →+ Cell g.domain
  | _, @last t C _ => init C t
  | _, @old _ C g => pad C g.read

theorem cancel (g : Chart s) (x : Cell g.domain) : g.read (g.write x) = x := by
  induction g with
  | last u => rfl
  | @old t C g ih =>
    change Cell (C::g.domain) at x
    refine by_parts (B := C) (s := g.domain) (P := fun u =>
      (old (B := C) g).read ((old g).write u) = u) ?_ x
    intro y z
    change join (g.read (g.write y)) z = join y z
    rw [ih]

def hit (g : Chart s) (x : Cell s) := g.write (g.read x) = x

theorem last_hit (L : Cell s →+ B.V) (x : Cell s) (y : B.V) :
    (last L).hit (join x y) ↔ L x = y := by
  change join x (L x) = join x y ↔ _
  simp only [join_inj,true_and]

theorem old_hit (g : Chart s) (x : Cell s) (y : B.V) :
    (old g).hit (join x y) ↔ g.hit x := by
  change join (g.write (g.read x)) y = join x y ↔ _
  rw [join_inj,and_iff_left rfl]
  rfl

end Chart

end QIso.Plot

