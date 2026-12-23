import Quasigroup.BlockRepresentative
import Quasigroup.LinearGenerators

/-! Solve a norm equation on an arbitrary product of full matrix
rings over finite fields with an arbitrary ring involution. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.StarBlocks
open Congruence Module
universe u v
variable {I : Type u} [LinearOrder I] [Fintype I] (K : I → Type v)
    [∀ i, Field (K i)] [∀ i, Finite (K i)] (m : I → ℕ) [∀ i, NeZero (m i)]

abbrev Factors (i : I) := End (K i) (Fin (m i) → K i)
abbrev Product := ∀ i, Factors K m i

variable [StarRing (Product K m)]

def orbits : Matching (Factors K m) :=
  pairing _ (fun i => end_ring (K i) (Fin (m i) → K i))

def fixedAnswers (h : Product K m) (hs : star h = h) (hu : IsUnit h) :
    (orbits K m).Ready h := by
  intro i t
  letI := (orbits K m).fixed i t
  refine Sesqui.simple (h i) ?_ (hu.map (Pi.evalRingHom (Factors K m) i))
  exact ((orbits K m).projects t h).trans (congrFun hs i)

def semisimple (h : Product K m) (hs : star h = h) (hu : IsUnit h) : Answer h :=
  (orbits K m).solve h hs hu (fixedAnswers K m h hs hu)
    (fun i => Linear.generators (K i) (m i)) (fun i => Linear.full (K i) (m i))

end QIso.StarBlocks
