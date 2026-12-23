import Quasigroup.JointFrameRatio
import Quasigroup.JointFrameScalarsList
import Quasigroup.JointFramePropagate
import Quasigroup.WittScalarLift
import Quasigroup.WittDecode

/-! Form candidates from one detected prime-field form. Each commuting scalar has only two labels, with or without the recovered refinement. -/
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
variable (S : Twins.Generators R)
variable [Finite K] [Module (ZMod p) K] (τ : K →+ ZMod p)

def tags := (scalars S) ×ˢ [false,true]

def tableFor (c : commuting R) : Q.X → Q.X → K :=
  Polar.reconstruct τ (fun x y => initial S (c.val x) y)

def tryTag (z : commuting R × Bool) : Option (Model K Q.X) :=
  let B := tableFor S τ z.1
  (Raw.candidate B (if z.2 then inferred S B else 0) z.2).check

theorem tags_length (pos : 0 < Q.a) (irr : ¬ Reducible (Q.preimage R) p Q.X) :
    (tags S).length ≤ 2*p^Q.a := by
  rw [tags,List.length_product,size_scalars,mul_comm]
  exact Nat.mul_le_mul_left 2 (commuting.size irr pos)

theorem covers_all (one : τ 1 = 1) (pos : 0 < Q.a)
    (irr : ¬ Reducible (Q.preimage R) p Q.X) (big : 1 < Nat.card R)
    (pres : Keeps R (pairingOf O)) (fix : Fixed R O.q) :
    ∃ z ∈ tags S, tryTag S τ z = some O := by
  letI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  obtain ⟨c,h⟩ := project_all O S τ one pos irr pres
  have b : tableFor S τ c = O.B.val := Polar.reconstructs τ O one h
  have q : (if O.marked then inferred S O.B.val else 0) = O.q := by
    cases t : O.marked with
    | false => exact (O.plain t).1.symm
    | true => exact inferred_eq O S t fix irr big
  refine ⟨(c,O.marked),List.mem_product.mpr
    ⟨all_scalars S _,by cases O.marked <;> simp⟩,?_⟩
  simp only [tryTag,b,q,Raw.decode]

end Frames

end QIso.Tensor.Problem
