import Quasigroup.DigitTraceLog
import Quasigroup.LiftMeterReturn

/-! Only a live color coset enters the primary schedule. Every empty answer has an empty trace at this boundary. -/
noncomputable section
set_option autoImplicit false
namespace QIso.DigitTrace
open LiftMeter CallCost
open Short Shifts Schreier VectorModel
universe u v w r t l
variable {G : Type u} [Group G] {n a m : ℕ} {b : Prices}
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 170000
open Glue
variable [Finite G] {I : Type u} {D : Type u} [AddCommGroup D] {R : Type} [AddCommGroup R]
    {Z : Type} {K : Type} {B : K → Type} [∀ k, AddCommGroup (B k)]
    {P : Action G I D R} {φ : ∀ k, R →+ B k} {f h : Pattern I R Z}

def MeterLog (M : Meter P φ f h n) (b : Prices) :=
  ∀ {g : G} {S : List G} (q : P.CoarseAnswer φ f h g S), Log (M.solve q).calls b

variable {M : Meter P φ f h n} (read : MeterLog M b)
  (s : State G) (hs : (reply s).Correct (P.Coarse φ f h))

def steps : Log (M.steps s hs) b :=
  match s with
  | none => Log.empty b
  | some (g,U) => read (g := g) (S := U) ⟨hs⟩

end QIso.DigitTrace

