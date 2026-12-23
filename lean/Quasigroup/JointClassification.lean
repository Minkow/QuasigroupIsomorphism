import Quasigroup.JointPrimitiveLaw
import Quasigroup.JointProjectiveMatch

/-! A uniform tensor reduction to two representation-theoretic propositions. The threshold coefficient is external and independent of the prime. This theorem counts recursive calls only. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Frames
open NaturalAction

structure ClassicalFacts (c : ℕ) : Prop where
  primitive : ∀ (p : ℕ) [Fact p.Prime], PrimitiveLaw.{u,v,w} p c
  graphs : ∀ (p : ℕ) [Fact p.Prime], ProjectiveLaw.{u,v,w} p

namespace ClassicalFacts
variable (h : ClassicalFacts.{u,v,w} c)

def threshold (c m : ℕ) := max 40 c * m

theorem high (c m : ℕ) : 40*m ≤ threshold c m :=
  Nat.mul_le_mul_right _ (le_max_left ..)

include h

theorem one : ClassicalLaw.{u,v,w} p m (threshold c m) :=
  to_classical (high c m) (h.primitive p) (Nat.mul_le_mul_right _ (le_max_right ..))

theorem two : FormDecoder.MatchLaw.{u,v,w} p m (threshold c m) :=
  matchLaw h.one (high c m) (h.graphs p)

def decoder (p m : ℕ) [Fact p.Prime] : FormDecoder.{u,v,w} p m (threshold c m) 4 :=
  h.one.decoder (high c m)

variable {Q} (s : Q.Input) (f : Q.Fits m) (B : Track.{u,t} p m Q.G)

def solve : Q.Charged := (h.decoder p m).answer s f h.two B

theorem correct (v : Q.M) :
    (h.solve s f B v).calls ≤ (max 1 m)^2*p^(8*m) ∧
    ∀ g, Q.P.error g = v ↔ (h.solve s f B v).reply.val.denotes g :=
  (h.decoder p m).answer_ok s f h.two B v

omit h [Fact p.Prime] in
theorem cutoff : p^(threshold c m) = (p^m)^(max 40 c) := by
  rw [threshold,Nat.mul_comm,pow_mul]

end ClassicalFacts

end QIso.Tensor.Problem
