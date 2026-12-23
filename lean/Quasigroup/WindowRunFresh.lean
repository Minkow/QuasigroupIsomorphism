import Quasigroup.FreshList
import Quasigroup.ChartAlphabet

/-! Greedy auxiliary directions. Given a list covering a set of high rank, each new direction takes at most one scan. Exhaustion is impossible under the stated cardinality inequality. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Geometry Geometry.Walk
variable {A : Type u} [DecidableEq A] {names : List A} {s : ℕ}

def augment (ρ : Finset A → ℕ) (L : List A) (S : Finset A) : ℕ → List A
  | 0 => []
  | k+1 =>
    let v := augment ρ L S k
    let base := v.toFinset ∪ S
    match L.find? (fun a => decide (ρ (insert a base) ≠ ρ base)) with
    | none => v
    | some a => a :: v

theorem fresh (R : Rank A) {D S : Finset A} {k : ℕ}
    (inside : D ⊆ names.toFinset) (room : k+S.card ≤ R.r D) :
    let v := augment R.r names S k
    v.length = k ∧ R.Adds S v ∧ v.toFinset ⊆ names.toFinset := by
  induction k with
  | zero => simp [augment]
  | succ k ih =>
    let v := augment R.r names S k
    let B := v.toFinset ∪ S
    have ih' : v.length = k ∧ R.Adds S v ∧ v.toFinset ⊆ names.toFinset := ih (by omega)
    have small : B.card < R.r D := by
      have b := card_union_le v.toFinset S
      have e := v.toFinset_card_le
      unfold B
      omega
    rw [augment]
    change let w := (match names.find? (fun a => decide (R.r (insert a B) ≠ R.r B)) with
      | none => v
      | some a => a :: v)
      w.length = k+1 ∧ R.Adds S w ∧ w.toFinset ⊆ names.toFinset
    cases e : names.find? (fun a => decide (R.r (insert a B) ≠ R.r B)) with
    | none =>
      obtain ⟨a,ha,h⟩ := R.large le_rfl small
      exact (List.find?_eq_none.mp e a (List.mem_toFinset.mp (inside ha))
        (decide_eq_true h)).elim
    | some a =>
      have hk := List.find?_some e
      have h : R.r (insert a B) ≠ R.r B := of_decide_eq_true hk
      exact ⟨congrArg Nat.succ ih'.1, Rank.adds_cons.mpr ⟨ih'.2.1,h⟩,
        by simpa only [List.toFinset_cons] using
          insert_subset (List.mem_toFinset.mpr (List.mem_of_find?_eq_some e)) ih'.2.2⟩

end QIso.WindowRun

