import Quasigroup.FollowResult
import Quasigroup.StackOutput

/-! A leaf group is a subgroup of the automorphism group of the source. Consequently every raw generator list has quadratic logarithmic length before merging. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

open Stack Schreier Short

theorem local_length {out : Option (Answer α)} {V : View C Q} {r : Answer α}
    (right : Represents V.live out) (short : Tiny out) (m : r ∈ out) {l : ℕ}
    (bound : Fintype.card α ≤ 2^l) [Nonempty α] :
    r.2.length ≤ l*(l+1) := by
  obtain rfl := Option.mem_def.mp m
  have rep (g : Perm α) (w : g ∈ groupOf r.2) : P.Iso Q (r.1*g) := by
    apply V.sound
    exact (right _).mpr ⟨r,List.mem_singleton_self _,
      mem_coset.mpr ⟨g,w,rfl⟩⟩
  have a : P.Iso Q r.1 := by simpa using rep 1 (Subgroup.one_mem _)
  have c (g : Perm α) (w : g ∈ groupOf r.2) : P.Iso P g := by
    have p := ((Stack.target P Q).cosets _ a _).mp (rep _ w)
    rwa [inv_mul_cancel_left] at p
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((short r rfl).trans (P.size_of_subgroup bound (groupOf r.2) c))

namespace Node
variable (b : Setup α n z s) (t : Terminal P Q) (x : α)
  (schedule : Route n z (initial P x))

theorem issued {X : Node P Q n z s} {r : Answer α}
    (e : program b t x schedule X = .stop (some r)) :
    ∃ (C : Config P) (V : View C Q) (a : C.Clear), r ∈ t.finish a V := by
  cases X with
  | root => rw [program] at e; contradiction
  | @active C h u v =>
    cases u with
    | done a =>
      rw [program,proceed,Instruction.stop.injEq] at e
      exact ⟨_,v,a,e⟩
    | more =>
      rw [program,proceed,after,branch] at e
      split at e <;> cases e

end Node

theorem record_length (b : Setup α n z s) (t : Terminal P Q) (x : α) (a : ℕ)
    {r : Answer α} (e : r ∈ collect (tree b t x a)) :
    r.2.length ≤ (n.log2+1)*(n.log2+2) := by
  haveI : Nonempty α := ⟨x⟩
  obtain ⟨_,eq⟩ := producer ((collect_iff _ _).mp e)
  obtain ⟨C,V,u,k⟩ := Node.issued b t x (agenda P b x) eq
  exact local_length (V := V) (t.exact u V) (t.short u V) k
    (b.ambient.trans Nat.lt_log2_self.le)

theorem combined_length (b : Setup α n z s) (t : Terminal P Q) (x : α) (a : ℕ)
    {r : Perm α} {L : List (Perm α)} (h : combine (tree b t x a) = some (r,L)) :
    L.length + 1 ≤ (tree b t x a).nodes * ((n.log2+1)*(n.log2+2)+1) :=
  (merged _ (fun _ h => record_length b t x a h) h).trans
    (Nat.mul_le_mul_right _ (collect_bound _ _ _))

end QIso.Follow

