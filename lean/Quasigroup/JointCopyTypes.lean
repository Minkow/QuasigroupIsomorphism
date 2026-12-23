import Quasigroup.JointLinkDecision
import Quasigroup.TwinCopies
import Quasigroup.JointDualSlot

/-! A condition on the original representations alone. It refers to no recognition decisions, chosen coordinates, or lift of a simple quotient. -/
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

abbrev meetingX := Q.Marginal.subtype.comp (Q.left.comp Q.meeting.subtype)
abbrev meetingY := Q.flip.Marginal.subtype.comp (Q.right.comp Q.meeting.subtype)

def FreeSide :=
  ∀ x ∈ Q.series 3, ∃ g, Q.left g = x ∧ Q.right g = 1

def Copies :=
  ∃ u : Q.X ≃+ Q.Y, ∀ (g : Q.meeting) x, u (Q.meetingX g x) = Q.meetingY g (u x)

def Paired :=
  ∃ u : Covector p Q.X ≃+ Q.Y, ∀ (g : Q.meeting) x,
    u (dualAction p Q.meetingX g x) = Q.meetingY g (u x)

def Matched := Q.FreeSide ∨ Q.Copies ∨ (LinearType (Q.series 3) ∧ Q.Paired)

variable {Q} {q : ℕ} (F : Q.SideProfile m q k) (H : Q.flip.SideProfile m q k)
  (l : F.recoveredN) (r : H.recoveredN)

include l r in
theorem Matched.compatible (a : Q.Matched) (d : LinearType F.R → F.HasDual) :
    Nonempty (Q.Link F H) := by
  by_cases b : (F.pair H Q.marginalPair).Full
  · exact ⟨fun h => (h b).elim⟩
  suffices Nonempty (F.Chosen H Q.marginalPair b) by
    obtain ⟨t⟩ := this
    exact ⟨fun _ => t⟩
  let C := F.fourthCore H Q.marginalPair l r
  rcases a with ind|⟨u,h⟩|⟨lin,u,h⟩
  · exfalso
    apply b
    rw [F.independent_iff H Q.marginalPair]
    intro c _
    exact ind _ ((show Q.series 3 = F.R from l).symm ▸ c.val.property)
  · exact F.equivalent H Q.marginalPair b C Q.Marginal.subtype_injective
      Q.flip.Marginal.subtype_injective u h
  exact F.dual H Q.marginalPair b C Q.Marginal.subtype_injective
    Q.flip.Marginal.subtype_injective (d ((show Q.series 3 = F.R from l) ▸ lin)) u h

end QIso.Tensor.Problem
