import Quasigroup.SweepRenew

/-! A single-root operation with no guesses in the redundant case. Its output is again a short partial table record, ready for the next root. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
namespace Problem
variable (o : Sheet H K) (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S)
  (K' : Stage Q) (a : Ink α)

def choices := if h : x ∈ H.S then renew o K' a else fresh o x u K' a h

theorem choices_exact : (extending o (inc x u) K' a).Exact (choices o x u K' a) := by
  unfold choices
  split
  next h =>
    have e : H.S = H'.S := by
      refine Subset.antisymm (inc x u) (fun y i => ?_)
      apply P.gen_le H.closed _ (u.symm.subset i)
      exact Set.insert_subset h Set.Subset.rfl
    exact renew_exact o K' a e
  exact fresh_exact _ _ _ _ _ _

def single := (extending o (inc x u) K' a).install _ (choices_exact o x u K' a)

theorem single_iff (f : Perm α) :
    f ∈ (single o x u K' a).data.read.accepts ↔ f ∈ o.data.read.accepts ∧ Rows H' K' a f :=
  (extending o (inc x u) K' a).result (choices_exact o x u K' a) f

def unchanged (e : H.S = H'.S) :=
  (extending o (H' := H') (le_of_eq e) K' a).install _ (renew_exact o K' a e)

theorem unchanged_iff (e : H.S = H'.S) (f : Perm α) :
    f ∈ (unchanged o K' a e).data.read.accepts ↔ f ∈ o.data.read.accepts ∧ Rows H' K' a f :=
  (extending o (H' := H') (le_of_eq e) K' a).result (renew_exact o K' a e) f

end Problem

end QIso.Sweep

