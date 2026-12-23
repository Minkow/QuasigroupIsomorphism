import Quasigroup.FollowAdvance

/-! Turn a returned generator set into a short record, without selecting from the predicate being solved. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
variable {H' : Stage P} {K' : Stage Q} {f g : Perm α}

open Glue
namespace Pack

def output : Reply (Perm α) → Option (Answer α)
  | .no => none
  | .yes r G => some (r,(Short.subset G).choose)

theorem output_correct (w : Reply (Perm α)) (g : Perm α) :
    w.denotes g ↔ Raw (output w) g := by
  cases w with
  | no => simp [Reply.denotes,Raw,output]
  | yes r G =>
    simp only [Raw,output,Option.toList_some,List.mem_singleton,exists_eq_left]
    change g ∈ coset r (Subgroup.closure G) ↔ g ∈ coset r (Short.groupOf _)
    rw [(Short.subset G).choose_spec.2.1]

theorem output_tiny (w : Reply (Perm α)) : Tiny (output w) := by
  cases w with
  | no => simp [Tiny,output]
  | yes r G =>
    intro a h
    obtain rfl := Option.mem_some_iff.mp h
    change 2^((Short.subset G).choose.length) ≤ Nat.card (Short.groupOf (Short.subset G).choose)
    rw [(Short.subset G).choose_spec.2.1]
    exact (Short.subset G).choose_spec.2.2

end Pack

end QIso.Follow

namespace QIso.Sweep.Problem
open QIso.Follow QIso.Glue QIso.Geometry Equiv
universe u
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
variable (b : Problem H K) (w : Reply (Perm α))
  (q : w.Correct (· ∈ (clipped H.S K.S b.rule).accepts))

include q in
theorem evaluated : Represents (clipped H.S K.S b.rule).accepts (Pack.output w) :=
  fun g => (q g).trans (Pack.output_correct w g)

include q in
theorem loaded (g : Perm α) :
    Reads H.S (Pack.output w) g ↔ g ∈ b.rule.accepts :=
  Pack.decode _ b.supported (T := K.S) (fun _ e => (b.check _ e).carries) (b.evaluated w q) g

def repack : Sheet H K where
  ink := b.ink
  data := {
    out := Pack.output w
    short := Pack.output_tiny w
    tight := by
      intro f g u v x i
      have a := b.evaluated w q
      have h : f x = anchor H.S K.S x := ((a f).mpr u).2 ⟨x,i⟩
      exact h.trans (Eq.symm (((a g).mpr v).2 ⟨x,i⟩))
    closed := (Set.ext (b.loaded w q)).symm ▸ b.rule.closed }
  check f v := b.check f ((b.loaded w q f).mp v)

theorem repack_eq : (b.repack w q).data.read.accepts = b.rule.accepts :=
  Set.ext (b.loaded w q)

end QIso.Sweep.Problem

