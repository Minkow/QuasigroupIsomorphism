import Quasigroup.PlotFormulaMove

/-! Postcompose the output alphabet without re-analyzing any table or changing a single graph or quadratic function. The color map need not be injective. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
variable {t : Shape.{u}} {Z : Type v}
open Restore
namespace Formula

variable {Y : Type w} (d : Z → Y)

def recolor (a : Plot.Key s Z) : Plot.Key s Y :=
  ⟨a.m,a.positive,a.k,a.q,a.linear,d ∘ a.lookup⟩

def map : {s : Shape.{u}} → Formula Z s → Formula Y s
  | _, constant z => constant (d z)
  | _, branch a g u => branch (recolor d a) g (fun i => map (u i))

theorem post {F : Formula Z s} {f : Cell s → Z} (h : Valid F f) :
    Valid (map d F) (d ∘ f) := by
  induction h with
  | @constant f => exact Valid.constant (f := d ∘ f)
  | @branch B s n f a g u h _ ih =>
    rw [map]
    apply Valid.branch _ ih
    intro x e
    exact h x (fun v => e (congrArg d v))

theorem recover {F : Formula Z s} {f : Cell s → Z} (h : Valid F f) :
    (map d F).evaluate = d ∘ f := correct (post d h)

theorem map_push (e : Move s t) (F : Formula Z s) :
    map d (F.push e) = (map d F).push e := by
  induction F generalizing t with
  | constant z => cases e; rfl
  | @branch B s n a g u ih =>
    cases e with
    | cons k e =>
      rw [push,map,map,push]
      exact congrArg (Formula.branch _ _) (funext fun i => ih i _)

end Formula

end QIso.Plot

