import Quasigroup.AxisStepsMotion
import Quasigroup.AxisStepsBase

/-! Solve on the generated triples and project every solution. Projection is valid for a non-injective first coordinate because the error is pulled back along this coordinate. -/
noncomputable section
set_option autoImplicit false
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup Mixed
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {H K : Subgroup G} {p N : ℕ}
set_option maxHeartbeats 980000

namespace Pair
variable (r : Pair H K) (S : List G) (A : Actions H K V p N)

variable {Y : Type w} [MulAction G Y] {U : List Y} {m : ℕ}
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
set_option synthInstance.maxHeartbeats 171000
set_option synthInstance.maxSize 8192

variable [Finite G] [Finite V] [Finite Y] [DecidableEq Y] [IsSolvable K]
    (oracle : MatrixSolver.{u,v,u} H V)
def answer (P : Patch (groupOf S) V) (w : V) :
    P.Counted w (budget N (width V)) := by
  letI := r.motion S V
  let a := mixed A oracle _ (r.input S base deg) (r.maps S A) (r.lifted S P) w
  refine ⟨⟨_,a.reply.property.send (r.source S) 1 ?_⟩,a.calls,a.within⟩
  intro g
  have lifts (x : r.joint S) : (r.lifted S P).error x = P.error (r.source S x) := by
    rw [lifted,Patch.fromFunction_value]
    rfl
  simp only [one_mul,lifts]
  constructor
  · intro h
    obtain ⟨x,e⟩ := r.onto S g
    exact ⟨x,e,e.symm ▸ h⟩
  rintro ⟨x,rfl,h⟩
  exact h

def solver : Calls.Solver G V := by
  intro T P w
  let a := r.answer T A base deg oracle P w
  exact listReply a.reply.val a.reply.property

end Pair

end QIso.AxisSteps

