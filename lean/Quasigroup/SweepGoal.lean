import Quasigroup.FollowSheet

/-! A local specification contains no answer. Its only data are point colors and a condition supported on the known points. A solver must return the entire clipped coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}

structure Problem (H : Stage P) (K : Stage Q) where
  ink : Ink α
  need : Guard α
  inside : need.On H.S

namespace Problem
variable (D : Problem H K)

def rule := D.need.meet (rows H K D.ink)
def target := clipped H.S K.S D.rule
def permits (f : Perm α) := P.Iso Q f ∧ f ∈ D.ink.accepts ∧ f ∈ D.rule.accepts

omit [Fintype α] in
theorem supported : D.rule.On H.S := D.inside.meet (rows_on H K D.ink)

omit [Fintype α] in
theorem check (f : Perm α) (h : f ∈ D.rule.accepts) : Rows H K D.ink f := h.2

end Problem

end QIso.Sweep

