import Quasigroup.BlockScanSpan

/-! An ordered list suffices to produce a spanning sublist with at most dim V distinct entries. This limits the subset pass to at most the number of vectors, also in odd characteristic. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V] [Fintype V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

def greedy : List V → Finset V
  | [] => ∅
  | x::xs =>
    let B := greedy xs
    if x ∈ hull B then B else insert x B

theorem subset (L : List V) : greedy L ⊆ L.toFinset := by
  induction L with
  | nil => exact Finset.empty_subset _
  | cons x xs ih =>
    rw [greedy,List.toFinset_cons]
    split
    · exact ih.trans (Finset.subset_insert ..)
    · exact Finset.insert_subset_insert x ih

theorem greedy_span (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (L : List V) :
    span (ZMod p) (greedy L : Set V) = span (ZMod p) (L.toFinset : Set V) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [greedy,List.toFinset_cons,Finset.coe_insert,span_insert,←ih]
    split
    · rename_i h
      exact (sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr ((hull_iff p).mp h))).symm
    · rw [Finset.coe_insert,span_insert]

theorem free (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (L : List V) :
    LinearIndepOn (ZMod p) id (greedy L : Set V) := by
  induction L with
  | nil => simp only [greedy,Finset.coe_empty]; exact linearIndepOn_empty _ _
  | cons x xs ih =>
    rw [greedy]
    split
    · exact ih
    · rename_i h
      rw [Finset.coe_insert,linearIndepOn_insert_iff]
      exact ⟨ih, fun k => False.elim (h ((hull_iff p).mpr (by simpa using k)))⟩

theorem masks (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (L : List V) :
    (greedy L).powerset.card ≤ Fintype.card V := by
  have a := LinearIndependent.fintype_card_le_finrank (free p L)
  change Fintype.card (greedy L) ≤ finrank (ZMod p) V at a
  rw [Fintype.card_coe] at a
  rw [Finset.card_powerset,←Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  exact (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos a)

end QIso.BlockScan

