import Quasigroup.JointFrameCandidates
import Quasigroup.JointFrameVerify

/-! Select the first verified hyperbolic action. Failed candidates are discarded locally. An empty list of accepted candidates does not constitute a negative isomorphism answer. -/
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
variable [Finite K] (S : Twins.Generators A.R)
variable [Module (ZMod p) K] [CharP K p] (τ : K →+ ZMod p)

def attempt (e : Over K A.R) (f : Q.Fits m) (hi : 40*m ≤ k) (r : A.Ready m k)
    (z : commuting A.R × Bool) : Option (A.Active m 4) :=
  (tryTag S τ z).bind fun D =>
    if ok : verify D A S = true then some (accept D A S e ok f hi r) else none

def findActive (e : Over K A.R) (f : Q.Fits m) (hi : 40*m ≤ k) (r : A.Ready m k) :=
  (tags S).findSome? (attempt A S τ e f hi r)

include x in
theorem found (one : τ 1 = 1) (a : Standard A.R O) :
    (findActive A S τ a.linear f hi r).isSome = true := by
  have big : 1 < Nat.card A.R := (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos).trans_lt
    (A.exceeds x f (by omega))
  obtain ⟨z,mz,u⟩ := covers_all O S τ one x.pos r.simple big a.fixes a.quadratic
  have t := success O A f hi r S a
  cases d : findActive A S τ a.linear f hi r with
  | some y => rfl
  | none =>
    have w := List.findSome?_eq_none_iff.mp d z mz
    simp only [attempt,u,Option.bind_some,dif_pos t] at w
    contradiction

end Frames

end QIso.Tensor.Problem
