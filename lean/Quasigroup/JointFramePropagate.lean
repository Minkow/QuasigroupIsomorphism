import Quasigroup.WittDifference
import Quasigroup.WittValueRead
import Quasigroup.JointFrameDisplacements

/-! Recover a marked quadratic refinement by starting with generator displacements. The propagation cap is the size of the slot. Invalid input is sent to a subsequent independent check. -/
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
open Polar.Values
variable (B : Q.X → Q.X → K)

def seeds : Finset (Q.X × K) :=
  Insert.insert (0,0) ((S.list ×ˢ elements Q.X).map fun z =>
    (z.1.val.val z.2 - z.2,B z.2 z.2 - B (z.1.val.val z.2) z.2)).toFinset

def witnessed := Values.loop B (Nat.card Q.X) (seeds S B)

def inferred := Values.read (witnessed S B)

omit [Module K Q.X] in
theorem has_seed (g : R) (u : g ∈ S.list) (x : Q.X) :
    (g.val.val x-x,B x x-B (g.val.val x) x) ∈ seeds S B :=
  Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(g,x),List.mem_product.mpr ⟨u,present x⟩,rfl⟩))

theorem valid_seed (m : O.marked = true) (k : Fixed R O.q) : Sound O.q (seeds S O.B.val) := by
  intro z h
  rcases Finset.mem_insert.mp h with rfl|e
  · exact (O.origin m).symm
  obtain ⟨⟨g,x⟩,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
  exact (O.delta m (k _ g.property x)).symm

theorem inferred_eq (t : O.marked = true) (fix : Fixed R O.q)
    (irr : ¬ Reducible (Q.preimage R) p Q.X) (big : 1 < Nat.card R) :
    inferred S O.B.val = O.q := by
  obtain ⟨a,b⟩ := Values.complete (O.minus t) (Nat.card Q.X) _
    (valid_seed O S t fix) (Nat.le_add_right _ _)
  have z : (0,0) ∈ witnessed S O.B.val := stays O.B.val _ _ (Finset.mem_insert_self ..)
  let U := support z b
  have d (g : R) (hg : g ∈ S.list) (x : Q.X) : g.val.val x-x ∈ U :=
    seen (stays O.B.val (Nat.card Q.X) _ (has_seed S O.B.val g hg x))
  exact funext (fun x => exact_read a (covers S U d irr big x))

end Frames

end QIso.Tensor.Problem
