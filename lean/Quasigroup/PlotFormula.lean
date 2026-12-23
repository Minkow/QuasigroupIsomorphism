import Quasigroup.PlotKeys

/-! A finite recursive formula with a scalar dictionary at each internal vertex. Each child is evaluated at the tuple with one slot removed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
variable {t : Shape.{u}} {Z : Type v}
open Restore

inductive Formula (Z : Type v) : Shape.{u} → Type (max (u+1) v) where
  | constant : Z → Formula Z []
  | branch {B : Block.{u}} {s : Shape.{u}} {n : ℕ} :
      Key (B::s) Z → (g : Fin n → Chart (B::s)) →
      ((i : Fin n) → Formula Z (g i).domain) → Formula Z (B::s)

namespace Formula

def evaluate : {s : Shape.{u}} → Formula Z s → Cell s → Z
  | _, constant z => fun _ => z
  | _, branch a g u =>
    run (List.ofFn (fun i => row (g i) (u i).evaluate)) a.evaluate

inductive Valid : {s : Shape.{u}} → Formula Z s → (Cell s → Z) → Prop where
  | constant {f : Cell [] → Z} : Valid (.constant (f 0)) f
  | branch {B : Block.{u}} {s : Shape.{u}} {n : ℕ} {f : Cell (B::s) → Z}
      {a : Key (B::s) Z} {g : Fin n → Chart (B::s)}
      {u : (i : Fin n) → Formula Z (g i).domain}
      (h : Near (List.ofFn g) a.evaluate f)
      (v : ∀ i, Valid (u i) (restrict f (g i))) : Valid (branch a g u) f

theorem correct {t : Formula Z s} {f : Cell s → Z} (h : Valid t f) : t.evaluate = f := by
  induction h with
  | @constant f =>
    funext x
    exact congrArg f (Plot.constant x).symm
  | @branch B s n f a g u h _ ih =>
    have e : List.ofFn (fun i => row (g i) (u i).evaluate) =
        rows (List.ofFn g) (restrict f) := by
      rw [rows,List.map_ofFn]
      exact congrArg List.ofFn (funext fun i => congrArg (row (g i)) (ih i))
    rw [evaluate,e]
    exact original _ _ _ h

def push : {s : Shape.{u}} → Formula Z s → {t : Shape.{u}} → Move s t → Formula Z t
  | _, constant z, _, .nil => constant z
  | _, branch a g u, _, .cons d e =>
    branch (a.push (.cons d e)) (fun i => (Move.cons d e).send (g i))
      (fun i => (u i).push ((Move.cons d e).descend (g i)))

end Formula

end QIso.Plot

