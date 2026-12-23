import Quasigroup.PhaseScanSize
import Quasigroup.PhaseScanCodes

/-! Count candidate constructions before duplicate removal. Summing over the chosen bases costs at most the number of generators times the number of positions. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable [DecidableEq X] [Fintype X]

open FlagScan
variable {B : Deck X}

def attempts (n : ℕ) (x : X) : List G → ℕ
  | [] => 0
  | g::T => (scan n x T).card * (overlap g T x).1 + attempts n x T

omit [NeZero n] in
theorem local_budget : attempts n x S ≤ S.length * Nat.card ↥(orbit S x) := by
  induction S with
  | nil => simp [attempts]
  | cons g S ih =>
    rw [attempts,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.add_le_add _ examined
    exact ih.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
      (Set.inclusion (enter (S := S) (x := x) (g := g))) (Set.inclusion_injective _)))

def roots (B : Deck X) (S : List G) :=
  (B.entries.filter fun x => decide (base B S x = x)).toFinset

theorem root_iff : x ∈ roots B S ↔ base B S x = x := by simp [roots,B.all]

theorem partition (B : Deck X) (S : List G) :
    ∑ x ∈ roots B S, Nat.card ↥(orbit S x) ≤ Fintype.card X := by
  have card (x : X) : Nat.card ↥(orbit S x) = (members S x).card := by
    have e : orbit S x = ↑(members S x) := Set.ext fun _ => mem.symm
    rw [e,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  simp_rw [card]
  rw [←Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro z u v
    have a := (same (B := B) (mem.mp u)).trans (root_iff.mp hx)
    have b := (same (B := B) (mem.mp v)).trans (root_iff.mp hy)
    exact ne (a.symm.trans b)

omit [NeZero n] in
theorem budget : ∑ x ∈ roots B S, attempts n x S ≤ S.length * Fintype.card X := by
  refine (Finset.sum_le_sum (fun x _ => local_budget (n := n) (x := x) (S := S))).trans ?_
  rw [←Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (partition B S)

end QIso.PhaseScan

