import Quasigroup.Chord
import Mathlib.Data.Multiset.MapFold
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Group.Basic

/-!
# Equality of bounded words from the cycle test

Words here have already been proved invariant under permutation, so we
represent them by multisets. No ambient vector space or unbounded
equivalence relation is assumed. The exact interface still needed from
the geometric construction is stated in Test.chart.
-/
set_option autoImplicit false
namespace QIso.Geometry
open Multiset

/-- Every edge is labelled by its occurrence, even when the directions
agree. Numeric indices are one option for finite examples. -/
structure ChordDataOn (X : Type*) [DecidableEq X] (m n : ℕ) where
  R : Rank X
  P : Finset X
  Q : Finset X
  b : X
  e : X
  sizeP : P.card = m
  sizeQ : Q.card = n
  he : e ∈ P
  hb : b ∉ P
  path : R.r P = P.card
  broken : R.r (insert b (P.erase e)) = P.card
  dep : R.r (insert b P) < (insert b P).card
  peel : R.CanPeel (P.erase e) (insert b Q)

abbrev ChordData := ChordDataOn ℕ

universe u
variable {A : Type u} [InvolutiveNeg A]
def opp (x : Multiset A) : Multiset A := x.map Neg.neg

@[simp] theorem opp_len (x : Multiset A) : (opp x).card = x.card := card_map _ _
@[simp] theorem opp_zero : opp (0 : Multiset A) = 0 := rfl
@[simp] theorem opp_add (x y : Multiset A) : opp (x+y) = opp x + opp y := map_add _ _ _
@[simp] theorem opp_singleton (a : A) : opp {a} = {-a} := rfl
@[simp] theorem opp_opp (x : Multiset A) : opp (opp x) = x := by
  simp [opp]

/-- Requirements on the local incidence calculation, prior to any use
of substitution or transitivity. The two tests in chart are definitions
of dependence on different lists of edges. -/
structure Test (A : Type u) [InvolutiveNeg A] (s : ℕ) where
  Z : Multiset A → Prop
  empty : Z 0
  opposite : ∀ a, Z ({a} + {-a})
  chart : ∀ x y, x ≠ 0 → y ≠ 0 → x.card + y.card ≤ 100*s → Z x →
    ∃ (X : Type u) (_ : DecidableEq X) (C : ChordDataOn X x.card y.card),
      (Z (x+y) ↔ C.R.r (C.P ∪ C.Q) < x.card + y.card) ∧
      (Z y ↔ C.R.r (insert C.b C.Q) < y.card + 1)

namespace Test
variable {s : ℕ} (T : Test A s) {x y z w : Multiset A}

theorem remove_zero (hx : T.Z x) (fit : x.card + y.card ≤ 100*s) :
    T.Z (x+y) ↔ T.Z y := by
  by_cases ex : x = 0
  · simp [ex]
  by_cases ey : y = 0
  · simp [ey, hx, T.empty]
  obtain ⟨_, _, C, a, b⟩ := T.chart x y ex ey fit hx
  rw [a, b]
  simpa only [C.sizeP, C.sizeQ] using C.R.cancel C.P C.Q C.b C.e C.he C.hb C.path C.broken C.dep C.peel

theorem pairs (x : Multiset A) (fit : 2*x.card ≤ 100*s) :
    T.Z (x + opp x) := by
  induction x using Multiset.induction_on with
  | empty => simpa using T.empty
  | @cons a x ih =>
    rw [← singleton_add, opp_add, opp_singleton,
      add_add_add_comm]
    rw [card_cons] at fit
    apply (T.remove_zero (T.opposite a) ?_).mpr (ih (by omega))
    simp
    omega

/-- The sign reversal needed for symmetry follows from cancellation.
This avoids an additional geometric axiom. -/
theorem flip (x : Multiset A) (fit : 2*x.card ≤ 100*s) (hx : T.Z x) :
    T.Z (opp x) :=
  (T.remove_zero hx (by rw [opp_len]; omega)).mp (T.pairs x fit)

def Same (x y : Multiset A) : Prop := T.Z (x + opp y)

theorem refl (x : Multiset A) (fit : x.card ≤ s) : T.Same x x :=
  T.pairs x (by omega)

theorem symm (h : T.Same x y) (fit : 2*(x.card + y.card) ≤ 100*s) :
    T.Same y x := by
  have h' := T.flip _ (by simpa using fit) h
  simpa [Same, add_comm] using h'

theorem trans (h : T.Same x y) (k : T.Same y z)
    (fit : x.card + 2*y.card + z.card ≤ 100*s) : T.Same x z := by
  unfold Same at *
  have joined : T.Z ((x + opp y) + (y + opp z)) :=
    (T.remove_zero h (by simp; omega)).mpr k
  rw [show x + opp y + (y + opp z) = y + opp y + (x + opp z) by ac_rfl] at joined
  exact (T.remove_zero (T.pairs y (by omega)) (by simp; omega)).mp joined

theorem add (h : T.Same x y) (k : T.Same z w)
    (fit : x.card + y.card + z.card + w.card ≤ 100*s) :
    T.Same (x+z) (y+w) := by
  unfold Same at *
  rw [opp_add, add_add_add_comm]
  exact (T.remove_zero h (by simp; omega)).mpr k

theorem substitute (fit : x.card + y.card + 2*z.card ≤ 100*s) :
    T.Same (x+z) (y+z) ↔ T.Same x y := by
  unfold Same
  rw [opp_add, add_add_add_comm, add_comm (x + opp y)]
  exact T.remove_zero (T.pairs z (by omega)) (by simp; omega)

/-- A genuine equivalence relation on the bounded domain only. -/
def equality : Setoid {x : Multiset A // x.card ≤ s} where
  r x y := T.Same x.val y.val
  iseqv := {
    refl := fun x => T.refl _ x.property
    symm := fun {x y} h => T.symm h (by have := x.property; have := y.property; omega)
    trans := fun {x y z} h k => T.trans h k (by
      have := x.property
      have := y.property
      have := z.property
      omega)
  }

end Test
end QIso.Geometry
