import Quasigroup.StackTable
import Quasigroup.SiftCost
import Quasigroup.ShortAnswer

/-! Compact the raw merged generators by a membership test on the input points. This procedure needs no supplied group oracle. -/
set_option autoImplicit false
namespace QIso.Stack
open Finset
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
open Equiv Schreier Short
variable {α : Type u} [DecidableEq α] [Finite α] {U : List α} {P Q : Table α}

def compact (U : List α) : Schreier.State (Perm α) → Schreier.State (Perm α)
  | none => none
  | some (r,L) => some (r,select (Sims.member U U.length) L)

variable (all : ∀ x, x ∈ U)
include all

theorem compact_correct {s : Schreier.State (Perm α)} (ok : (target P Q).Matches s) :
    (target P Q).Matches (compact U s) := by
  cases s with
  | none => exact ok
  | some a =>
    obtain ⟨r,L⟩ := a
    exact ⟨ok.1,(Short.generates (Sims.faithful all) _).trans ok.2⟩

theorem compact_size {s : Schreier.State (Perm α)} {r : Perm α} {L : List (Perm α)}
    (e : compact U s = some (r,L)) : 2^L.length ≤ Nat.card (groupOf L) := by
  cases s with
  | none => cases e
  | some a =>
    obtain ⟨u,T⟩ := a
    simp only [compact,Option.some.injEq,Prod.mk.injEq] at e
    rw [← e.2]
    exact Short.short (Sims.faithful all) _

omit all [Finite α] in
theorem compact_answer [Fintype α] [Nonempty α] (full : ∀ x, x ∈ U)
    {s : Schreier.State (Perm α)} (ok : (target P Q).Matches s) {l : ℕ}
    (bound : Fintype.card α ≤ 2^l) {r : Perm α} {L : List (Perm α)}
    (e : compact U s = some (r,L)) :
    P.Iso Q r ∧ groupOf L = P.aut ∧ L.length ≤ l*(l+1) := by
  have a := compact_correct full ok
  rw [e] at a
  have eq : groupOf L = P.aut := a.2
  have b := compact_size full e
  rw [eq] at b
  exact ⟨a.1,eq,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (b.trans (P.size_of_subgroup bound P.aut (fun _ hg => hg)))⟩

end QIso.Stack

