import Quasigroup.FollowTerminal

/-! Compile the finite source agenda into the search driver. All siblings use the same suffix of the agenda, including a sibling with no surviving solutions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Stack
variable (b : Setup α n z s) (t : Terminal P Q)

inductive Node (P Q : Table α) (n z : ℕ) (s : Scale) : Type (u+1)
  | root
  | active {C : Config P} (ok : C.Proper s) (r : Route n z C) (v : View C Q)

namespace Node

def measure : Node P Q n z s → Option (State s)
  | .root => none
  | .active (C := C) h _ _ => some (C.state h)

def accepts : Node P Q n z s → Perm α → Prop
  | .root,g => P.Iso Q g
  | .active _ _ v,g => g ∈ v.live

def branch (ok : D.Proper s) (r : Route n z D) (l : List (View D Q)) :
    Instruction (Node P Q n z s) (Answer α) :=
  if a : 0 < l.length then .fork l.length a fun i => .active ok r (l.get i)
  else .stop none

def after (h : C.Proper s) (e : Event n z C D k) (r : Route n z D) (v : View C Q) :=
  branch ((e.paid b h).step.proper h) r (respond b.ambient e v).branches

def proceed {C : Config P} (h : C.Proper s) (r : Route n z C) (v : View C Q) :
    Instruction (Node P Q n z s) (Answer α) :=
  match r with
  | .done e => .stop (t.finish e v)
  | .more e q => after b h e q v

def program (x : α) (schedule : Route n z (initial P x)) :
    Script (Node P Q n z s) (Answer α)
  | .root => .fork (Fintype.card α) (Fintype.card_pos_iff.mpr ⟨x⟩)
    fun i => .active (initial_proper P b x) schedule (View.seed P Q x ((Fintype.equivFin α).symm i))
  | .active h r v => proceed b t h r v

end Node

end QIso.Follow

