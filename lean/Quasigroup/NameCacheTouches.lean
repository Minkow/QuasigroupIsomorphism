import Quasigroup.NameCacheSparse
import Quasigroup.NameRoundsNext
import Quasigroup.NameRoundsBounds
import Quasigroup.NameRoundsInitial

/-! Count uses of a previous name or of the input vector map in an entire source pass. Each observation uses two previous labels and each old tag uses one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameCache
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts
universe u v w t
variable {G : Type u} [Group G] {I J X Y : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 310000

open NameLift NameRounds Geometry Outline

def touches [Fintype I] (R : Rows I X) (weight : X → ℕ) :=
  ∑ i, ∑ a ∈ R.row i, weight a

theorem touch_cap [Fintype I] (R : Rows I X) (weight : X → ℕ) {m r : ℕ}
    (hw : ∀ a, weight a ≤ m) (hs : ∀ i, (R.row i).card ≤ r) :
    touches R weight ≤ Nat.card I * (r*m) := by
  rw [Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (g := fun _ => r*m) (fun i _ => ?_)).trans (by simp)
  refine (Finset.sum_le_sum (s := R.row i) (g := fun _ => m) (fun a _ => hw a)).trans ?_
  simpa using Nat.mul_le_mul_right m (hs i)

def uses {T : Type u} : More T → ℕ
  | .inl _ => 1
  | .inr _ => 2

def vectorsUsed {V : Type u} : Start V → ℕ
  | .inl _ => 0
  | .inr _ => 1

variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
    {A : Profile P V} {B : Profile Q W} (h : Bounds A B n)

include h in
theorem next_cap (j : ℕ) :
    touches (later A j) uses ≤ n * ((3*n+1)*2) := by
  refine (touch_cap _ _ (m := 2) (fun a => by cases a <;> simp [uses])
    (entries A j)).trans ?_
  exact Nat.mul_le_mul ((NameRounds.size A _).trans h.source)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.source) _))

include h in
theorem first_cap [Fintype V] :
    touches (first A) vectorsUsed ≤ n * (1+4*n^2) := by
  have v : Nat.card V ≤ 4*n^2 := by
    refine h.vector.trans ?_
    rw [mul_comm 2 (costLog n),pow_mul,costLog,pow_succ]
    have k := Nat.log2_self_le (show n ≠ 0 from by have := h.big; omega)
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 k) 2).trans (by nlinarith)
  have q : Fintype.card (Start V) ≤ 1+4*n^2 := by
    rw [←Nat.card_eq_fintype_card,Start,Nat.card_sum,Nat.card_unique]
    exact Nat.add_le_add_left v 1
  refine (touch_cap _ _ (m := 1) (fun a => by cases a <;> simp [vectorsUsed])
    (fun i => (Finset.card_le_univ _).trans q)).trans ?_
  rw [mul_one]
  exact Nat.mul_le_mul_right _ ((NameRounds.size A _).trans h.source)
end QIso.NameCache

