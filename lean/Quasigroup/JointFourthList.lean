import Quasigroup.JointDecoder
import Quasigroup.JointProjection
import Quasigroup.TwinFourth

/-! Compute the joint fourth derived group on the faithful pair base. Keep a membership procedure for its subgroups. -/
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

abbrev meeting := derived (⊤ : Subgroup Q.Joint) 4

def meetingTrack : Track.{v,v} p (Q.a+Q.b) Q.Joint :=
  letI := Q.xAction
  letI := Q.yAction
  ⟨Q.X × Q.Y, Q.pairBase,
    Q.pairBase_ok,Q.pair_card.le,Q.pairBase_length.le.trans (Track.room _ _)⟩

def meetingTest : Q.Joint → List Q.Joint → Bool :=
  Sims.member Q.meetingTrack.U (p^(Q.a+Q.b))

theorem meeting_iff (g : Q.Joint) (T : List Q.Joint) :
    Q.meetingTest g T = true ↔ g ∈ groupOf T :=
  Sims.decides Q.meetingTrack.points Q.meetingTrack.ok g T

abbrev budget4 := Nat.log2 (p^((Q.a+Q.b)*(Q.a+Q.b)))

theorem room4 : Nat.card Q.Joint < 2^(Q.budget4+1) :=
  (Q.meetingTrack.order Q.pairBase_length.le).trans_lt Nat.lt_log2_self

variable (s : Q.Input)

def fours := NormalList.down Q.meetingTest (s.val.map Q.projection) Q.budget4 4

theorem fours_eq : groupOf (Q.fours s) = Q.meeting :=
  (NormalList.computes Q.meeting_iff Q.room4 (Q.projection_list s) 4).1

def meetingInput : Mixed.Input Q.meeting :=
  ({ gens := s.val.map Q.projection, all := Q.projection_list s, member := Q.meetingTest,
     test := Q.meeting_iff } : Mixed.Input Q.Joint).sub _ _
      (Mixed.Projection.typed_all _ _ (Q.fours_eq s))

theorem list_length : (Q.meetingInput s).gens.length ≤ Q.budget4 := by
  have e : (Q.fours s).length ≤ Q.budget4 :=
    NormalList.short_each Q.meeting_iff Q.room4 (Q.projection_list s) 4
  simpa only [meetingInput,Mixed.Input.sub,Mixed.Projection.typed,List.length_map,
    List.length_attach] using e

end QIso.Tensor.Problem
