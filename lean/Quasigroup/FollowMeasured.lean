import Quasigroup.FollowCheckpoint
import Quasigroup.SweepLedger

/-! An ordinary edge with r names needs at most r times n provisional root images and r times n times (n plus two) plus two color tests. No exponential dependence on the length of the root list is part of this reduction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep
variable {I : Type v} {A : Finset H.Orbits} {B : Finset K.Orbits} {a : Ink α}
namespace Guide
open Carry
variable (d : Guide H K A B a I) (o : Sheet H K) (r : List I)

def measured := Names.evaluate o (paint o A B a) d.src d.dst d.list
  (H' := expand H A) d.fills (expand K B)

theorem measured_eq : (d.measured o).value = d.extend o :=
  Names.evaluate_eq _ _ _ _ _ _ _

theorem comparisons (high : Fintype.card α ≤ n) :
    (d.measured o).tries ≤ d.list.length*n ∧
    (d.measured o).log.length ≤ d.list.length*(n*(n+2))+2 ∧
    ∀ c ∈ (d.measured o).log,
      Nat.card c.positions ≤ (n+n^2)^2 ∧ Nat.card c.target ≤ (n+n^2)^2 := by
  let i := paint o A B a
  let t := Names.measured o i d.src d.dst d.list
  have u := Names.measured_cost o i d.src d.dst d.list high
  have v := Problem.inspect_cost t.value (expand K B) i
  unfold measured Names.evaluate
  dsimp only [Trace.next,Problem.repeated,Problem.issue]
  rw [List.length_append]
  have w := Nat.add_le_add u.2 v.2
  exact ⟨(Nat.add_le_add u.1 v.1.le).trans (by simp),
    w,fun c _ => c.size high⟩

end Guide

end QIso.Follow

