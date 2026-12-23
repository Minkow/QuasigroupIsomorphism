import Supplement.Ranking.Service
import Supplement.Grids.Conclusion
import Supplement.OperationBound

/-!
# A single joint rank construction for the whole tagged menu

The finite input supplies a list covering the coordinate types and
decidable equality in each component. Work counts one slot probe and
each coordinate comparison reached by that probe. The number of
comparisons may depend on the supplied list length. No price for the
bit representation of colors or for computing the slot order is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Equiv KnownBoard Latin AllOrders Verification Colors
universe u v w t
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

namespace Ranking
variable {k n : ℕ} (D : Cut k) (law : Laws.{0} 40)

def solveTable : Driver (Fin n) k n (Output (Fin n)) :=
  fun x y U V => namedTables D law U V x y

def readTable : Driver (Fin n) k n Meter :=
  fun x y U V => Read.namedTable D law U V x y

def solveSquare (a : Fin n × Fin n) (m : Mode) :
    Driver (Point (Fin n)) k n (Output (Point (Fin n))) :=
  fun x y U V => namedSquares D law U V a m x y

def readSquare (a : Fin n × Fin n) (m : Mode) : Driver (Point (Fin n)) k n Meter :=
  fun x y U V => Read.namedSquare D law U V a m x y

def Evidence (D : Cut k) (law : Laws.{0} 40) (n : ℕ) : Prop :=
  ∀ {I : Type w} (r : I → ℕ) {C : I → Type t} [∀ i, DecidableEq (C i)],
    (∀ i, r i ≤ k) → ∀ (is : List I) (all : ∀ i, i ∈ is),
      (∀ f h : Tables (Fin n) r C, Service D is.length (fun _ => join r is all f h k)
        (solveTable D law) (readTable D law)
        (fun U V => coloredTables D law U V r f h)
        (fun U V => Read.coloredTable D law U V r f h)
        (fun U V => ¬ ∃ g, U.Iso V g ∧ MatchesAll r f h g)) ∧
      (∀ (a : Fin n × Fin n) (m : Mode) (f h : Tables (Point (Fin n)) r C),
        Service D is.length (fun _ => join r is all f h k)
          (solveSquare D law a m) (readSquare D law a m)
          (fun U V => coloredSquares D law U V a m r f h)
          (fun U V => Read.coloredSquare D law U V a m r f h)
          (fun U V => ¬ ∃ g, m.Rel U V g ∧ MatchesAll r f h g))

theorem evidence (hn : 0 < n) (g : Grids.Evidence.{w,t} D law n) :
    Evidence.{w,t} D law n := by
  intro I r C _ ar is all
  obtain ⟨tb,sq⟩ := g.extra r (C := C) ar
  constructor
  · intro f h
    have z := store r is all f h k
    have s : Nat.card (Fin n) ≤ 3*n := by rw [Nat.card_fin]; omega
    exact serve D (fun _ => join r is all f h k) _ _ _ _ _ (tb f h)
      (z.substitute _ (solveTable D law)) (z.substitute _ (readTable D law))
      (charge D hn s r is all f h)
  intro a m f h
  have z := store r is all f h k
  have s : Nat.card (Point (Fin n)) ≤ 3*n := by
    rw [Point,Role,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  exact serve D (fun _ => join r is all f h k) _ _ _ _ _ (sq a m f h)
    (z.substitute _ (solveSquare D law a m)) (z.substitute _ (readSquare D law a m))
    (charge D hn s r is all f h)

end Ranking

theorem Inputs.finiteColors (h : Inputs.{0}) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Guarantees.{u,v,w,t} (cutoff k) h.laws n ∧
    Verification.Evidence.{w,t} (cutoff k) h.laws n ∧
    Grids.Evidence.{w,t} (cutoff k) h.laws n ∧
    Ranking.Evidence.{w,t} (cutoff k) h.laws n ∧
    PrimeCuts.tableZ n Rebuilt.saving = orderCut n (10^12) ∧
    (cutoff k).bound n = (cutoff k).factor * Paper.ceiling n 40 (1/10^12) := by
  obtain ⟨a,b,c,d⟩ := Inputs.grids.{u,v,w,t} h k hn
  exact ⟨a,b,c,Ranking.evidence _ _ hn c,d,Paper.bound_eq _ _⟩

end QIso.Supplement
