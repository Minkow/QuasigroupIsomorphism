import Supplement.Ranking.Vector
import Supplement.Grids.Tests

/-!
# Comparing a finite list of color coordinates

The supplied list need only cover the coordinate set. Repeated
coordinates are harmless and their inspections are charged. With
an empty list the value type has at most one element.
-/
set_option autoImplicit false
namespace QIso.Supplement.Ranking
open Grids
universe u v
variable {I : Type u} {C : I → Type v} [∀ i, DecidableEq (C i)]
  (is : List I) (all : ∀ i, i ∈ is)

abbrev Key (C : I → Type v) := ∀ i, Option (C i)

def fields (a b : Key C) : Test :=
  Test.scan (fun i => Test.atom (decide (a i = b i))) is

include all

theorem fields_spec (a b : Key C) : Judges (fields is a b) (a = b) is.length := by
  have t := Judges.scan (fun i => Judges.atom_test (a i = b i)) is
  rw [Nat.mul_one] at t
  exact t.congr ⟨fun h => funext fun i => h i (all i),by rintro rfl i _; rfl⟩

def components (C : I → Type v) [∀ i, DecidableEq (C i)] (is : List I)
    (all : ∀ i, i ∈ is) : Comparison (Key C) where
  test a b := let t := fields is a b; (t.ok,t.spent)
  correct a b := (fields_spec is all a b).correct

theorem components_bound (a b : Key C) :
    ((components C is all).test a b).2 ≤ is.length :=
  (fields_spec is all a b).limit

end QIso.Supplement.Ranking
