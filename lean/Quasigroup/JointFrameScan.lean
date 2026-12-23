import Quasigroup.JointFrameChoose
import Quasigroup.WittCharacter

/-! Single-slot recognition uses only the commuting field and generators. The structural hypothesis occurs in the proof of success, outside the scan. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Frames
open Invariants Parabolic Parabolic.Side Signed
variable {K : Type v} [Field K] [Module K Q.X]
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

open Polar
variable (O : Model K Q.X)
variable (A : Q.Anchor) (f : Q.Fits m) (x : Q.Base k) (hi : 40*m ≤ k)
  (r : A.Ready m k)
variable (S : Twins.Generators A.R)

def scan (x : Q.Base k) (hi : 40*m ≤ k) (f : Q.Fits m) (r : A.Ready m k) :
    Option (A.Active m 4) := by
  letI := commuting.field x.pos r.simple
  letI := evaluation A.R
  letI : CharP (commuting A.R) p := characteristic (R := A.R) x.pos
  letI : FiniteDimensional (ZMod p) (commuting A.R) := Module.Finite.of_finite
  exact findActive A S (character p (commuting A.R)) (intrinsic x.pos r.simple) f hi r

theorem scan_ok (h : FormType A.R) : (scan A S x hi f r).isSome = true := by
  letI := commuting.field x.pos r.simple
  letI := evaluation A.R
  letI : CharP (commuting A.R) p := characteristic (R := A.R) x.pos
  letI : FiniteDimensional (ZMod p) (commuting A.R) := Module.Finite.of_finite
  obtain ⟨U,a⟩ := h.intrinsic A f x hi r
  exact found U A f x hi r S _ (character_one p (commuting A.R)) a

def readForm (f : Q.Fits m) (x : Q.Base k) (hi : 40*m ≤ k)
    (r : A.Ready m k) (h : FormType A.R) : A.Active m 4 :=
  (scan A S x hi f r).get (scan_ok A f x hi r S h)

theorem read_exact (h : FormType A.R) :
    scan A S x hi f r = some (readForm A S f x hi r h) := (Option.some_get _).symm

end Frames

end QIso.Tensor.Problem
