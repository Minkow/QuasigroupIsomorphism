import Quasigroup.SummandSelect
import Quasigroup.SummandIndependent
import Quasigroup.ForecastIndependent

/-! Return the entire independent board in a fixed order. Each entry comes from the corresponding cell of its own recorded representation. -/
set_option autoImplicit false
namespace QIso.Summands
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) (S : Finset X) (L : List X) {W l d p s r k j : ℕ}
open Returns
variable {D : ℝ} {m : ℕ} {C E : Finset Y} {e : X ≃+ Y}
  (a : carries e.toEquiv A C) (b : carries e.toEquiv B E)
variable (xs : List X) (all : ∀ x, x ∈ xs)
variable [Fact p.Prime] [Module (ZMod p) X]

def Wins (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (w : Board (Fin r) X) :=
  Allowed A B K L w (chosen A B K L xs w) ∧
    LinearIndependent (ZMod p) (chosen A B K L xs w)

include all in
theorem board (y : Fintype.card X ≤ 2*(plus (rareSum A B K) (sums L)).card)
    (z : power A * num (plus B (sums L))^3 < target p r X) :
    ∃ w : Board (Fin r) X, Wins A B K L xs p w := by
  let S := plus (rareSum A B K) (sums L)
  let f := select A B K L xs
  have v (x : X) (u : x ∈ S) : f x ∈ A ∧ x - f x ∈ plus B (sums L) :=
    remainder _ _ _ _ (selection A B K L xs all _ u)
  obtain ⟨w,t,c⟩ := independent A _ _ (fun x => x ∈ S) v (dense _ y) z
  refine ⟨w,?_,c.comp (flat r) (flat r).injective⟩
  intro i
  exact selection A B K L xs all _ (t (flat r i).1 (flat r i).2)

def accepts (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (w : Board (Fin r) X) :=
  let x := chosen A B K L xs w
  decide (∀ i, x i ∈ options A B K L (addresses w i)) && Forecast.free p x

theorem accepts_iff (w : Board (Fin r) X) :
    accepts A B K L xs p w = true ↔ Wins A B K L xs p w := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,Forecast.independent_test,Wins,Allowed]

include all in
theorem find (y : Fintype.card X ≤ 2*(plus (rareSum A B K) (sums L)).card)
    (z : power A * num (plus B (sums L))^3 < target p r X)
    (boards : List (Board (Fin r) X)) (every : ∀ w, w ∈ boards) :
    ∃ w, boards.find? (accepts A B K L xs p) = some w ∧ Wins A B K L xs p w := by
  cases h : boards.find? (accepts A B K L xs p) with
  | none =>
    obtain ⟨w,u⟩ := board A B K L xs all y z
    exact (List.find?_eq_none.mp h w (every _) ((accepts_iff _ _ _ _ _ _).mpr u)).elim
  | some w => exact ⟨_,rfl,(accepts_iff _ _ _ _ _ _).mp (List.find?_some h)⟩

end QIso.Summands

