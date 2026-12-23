import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.BigOperators

/-!
# The first occurrence of a joint color

The comparison returns a verdict and a charge. One extra unit pays for
probing a slot. The scan stops at the first match. In particular the
scan for an occupied key cannot run past the end of the list.
-/
set_option autoImplicit false
namespace QIso.Supplement.Ranking
universe v
variable {Z : Type v} {N : ℕ}

structure Comparison (Z : Type v) where
  test : Z → Z → Bool × ℕ
  correct : ∀ a b, (test a b).1 = true ↔ a = b

namespace Comparison
variable (c d : Comparison Z) (v : Fin N → Z)

def first (z : Z) : List (Fin N) → Option (Fin N) × ℕ
  | [] => (none,0)
  | i :: is =>
    let t := c.test z (v i)
    if t.1 then (some i,t.2+1) else
      let r := first z is
      (r.1,t.2+1+r.2)

theorem first_found (z : Z) (xs : List (Fin N)) (h : ∃ i ∈ xs, z = v i) :
    ∃ j, (c.first v z xs).1 = some j ∧ z = v j := by
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    rw [first]
    split
    · rename_i a
      exact ⟨i,rfl,(c.correct _ _).mp a⟩
    rename_i a
    apply ih
    obtain ⟨j,hj,e⟩ := h
    rcases List.mem_cons.mp hj with rfl|t
    · exact (a ((c.correct _ _).mpr e)).elim
    exact ⟨j,t,e⟩

theorem same_first (z : Z) (xs : List (Fin N)) :
    (c.first v z xs).1 = (d.first v z xs).1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : z = v i
    · simp only [first,if_pos ((c.correct _ _).mpr h),if_pos ((d.correct _ _).mpr h)]
    simp only [first,if_neg (mt (c.correct _ _).mp h),if_neg (mt (d.correct _ _).mp h),ih]

theorem first_bound (t : ℕ) (h : ∀ a b, (c.test a b).2 ≤ t)
    (z : Z) (xs : List (Fin N)) :
    (c.first v z xs).2 ≤ xs.length*(t+1) := by
  induction xs with
  | nil => simp [first]
  | cons i xs ih =>
    rw [first,List.length_cons,Nat.succ_mul]
    have u := h z (v i)
    split <;> dsimp only <;> omega

def slot (i : Fin N) : Fin N × ℕ :=
  let t := c.first v (v i) (List.finRange N)
  (t.1.getD i,t.2)

theorem chosen (i : Fin N) :
    (c.first v (v i) (List.finRange N)).1 = some (c.slot v i).1 ∧
    v i = v (c.slot v i).1 := by
  obtain ⟨j,p,e⟩ := c.first_found v (v i) (List.finRange N) ⟨i,List.mem_finRange _,rfl⟩
  simp only [slot,p,Option.getD_some]
  exact ⟨trivial,e⟩

theorem slot_iff (i j : Fin N) : (c.slot v i).1 = (c.slot v j).1 ↔ v i = v j := by
  constructor
  · intro e
    rw [(c.chosen v i).2,e,←(c.chosen v j).2]
  intro e
  exact Option.some.inj ((c.chosen v i).1.symm.trans
    ((congrArg (fun z => (c.first v z (List.finRange N)).1) e).trans (c.chosen v j).1))

theorem same_slot (i : Fin N) : (c.slot v i).1 = (d.slot v i).1 :=
  Option.some.inj ((c.chosen v i).1.symm.trans
    ((c.same_first d v (v i) _).trans (d.chosen v i).1))

end Comparison
end QIso.Supplement.Ranking
