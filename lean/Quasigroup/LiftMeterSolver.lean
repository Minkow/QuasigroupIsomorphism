import Quasigroup.LiftMeterPlan
import Quasigroup.PrimePass

/-! Retain the measured result of the prime solver on the actual stabilizer returned by the graph. Erasing the counter gives an ordinary residual solver. -/
set_option autoImplicit false
namespace QIso.LiftMeter
open Short Shifts Schreier VectorModel
universe u v w r t l
variable {G : Type u} [Group G] {n b a m : ℕ}
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 170000
open Glue
variable [Finite G] {I : Type u} {D : Type u} [AddCommGroup D] {R : Type} [AddCommGroup R]
    {Z : Type} {K : Type} {B : K → Type} [∀ k, AddCommGroup (B k)]
    {P : Action G I D R} {φ : ∀ k, R →+ B k} {f h : Pattern I R Z}

structure Meter (P : Action G I D R) (φ : ∀ k, R →+ B k) (f h : Pattern I R Z) (n : ℕ) where
  solve : ∀ {g : G} {S : List G} (q : P.CoarseAnswer φ f h g S),
    Gluing.Calls.Result (q.live.System f.times (P.target f h g) φ) n

namespace Meter
variable (M : Meter P φ f h n)

def erase : P.Solver φ f h := fun q =>
  let v := M.solve q
  ⟨v.state,v.correct⟩

def steps (s : State G) (hs : (reply s).Correct (P.Coarse φ f h)) : ℕ :=
  match s with
  | none => 0
  | some (g,S) => (M.solve (g := g) (S := S) ⟨hs⟩).calls

theorem upper (s : State G) (hs : (reply s).Correct (P.Coarse φ f h)) : M.steps s hs ≤ n := by
  match s with
  | none => exact Nat.zero_le _
  | some (g,S) => exact (M.solve (g := g) (S := S) ⟨hs⟩).upper

end Meter

end QIso.LiftMeter

