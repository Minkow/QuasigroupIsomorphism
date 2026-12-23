import Quasigroup.FollowGuard
import Quasigroup.ShortAnswer

/-! Output records for partial transporters. Each later call can read the coset through the representative and generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

open Schreier
abbrev Answer (α : Type u) := Perm α × List (Perm α)

def Represents (A : Set (Perm α)) (out : Option (Answer α)) :=
  ∀ g, g ∈ A ↔ ∃ y ∈ out.toList, Stack.represents y g

omit [Fintype α] in
theorem denotes_iff {A : Set (Perm α)} {out : Option (Answer α)} :
    Represents A out ↔ (reply out).Correct (· ∈ A) := by
  cases out with
  | none => simp [Represents,Glue.Reply.Correct,reply,Glue.Reply.denotes]
  | some r => simp [Represents,Glue.Reply.Correct,Stack.represents]

def Tiny (out : Option (Answer α)) :=
  ∀ a ∈ out, 2^a.2.length ≤ Nat.card (Short.groupOf a.2)

end QIso.Follow
