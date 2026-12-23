import Quasigroup.PlotFormula

/-! Transport the entire formula, using the same index at every branch. The final table comparator is exact for every proposed componentwise change of variables. -/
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

theorem parallel {A : Type w} {D : Type t} {R : A → D → Prop} {n : ℕ}
    (a : Fin n → A) (d : Fin n → D) (h : ∀ i, R (a i) (d i)) :
    List.Forall₂ R (List.ofFn a) (List.ofFn d) := by
  rw [List.ofFn_eq_map,List.ofFn_eq_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  suffices ∀ l : List (Fin n), List.Forall₂ (fun i j => R (a i) (d j)) l l from this _
  intro l
  induction l with
  | nil => exact .nil
  | cons i l ih => exact .cons (h i) ih

theorem equivariant (F : Formula Z s) (e : Move s t) (x : Cell s) :
    (F.push e).evaluate (e.act x) = F.evaluate x := by
  induction F generalizing t with
  | constant z =>
    cases e
    rfl
  | @branch B s n a g u ih =>
    cases e with
    | @cons B C s t d e =>
      let E := Move.cons d e
      rw [push,evaluate,evaluate]
      apply maps (e := E.act.toEquiv) _ (a.transport E) x
      apply parallel
      intro i
      exact ⟨(E.descend (g i)).act.toEquiv,E.read (g i),E.write (g i),ih i _⟩

theorem check_exact {F : Formula Z s} {f : Cell s → Z} (h : Valid F f)
    (e : Move s t) (g : Cell t → Z) :
    (F.push e).evaluate = g ↔ ∀ x, g (e.act x) = f x := by
  constructor
  · intro a x
    rw [← a,equivariant,correct h]
  intro v
  funext y
  obtain ⟨x,rfl⟩ := e.act.surjective y
  rw [equivariant,correct h,v]

end Formula

end QIso.Plot

