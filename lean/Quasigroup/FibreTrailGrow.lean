import Quasigroup.FibreTrailStep

/-! Each greedy enlargement adds one common root and at most one row to the derivation of any point. Its complement satisfies the same squaring estimate as the unrestricted cover. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreTrail
open Finset Module Gluing Glue Glue.Family
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {h a : ℕ}
    {k : Type v} [Field k] {E : V.Names → Type w} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] {L : V.Equations a k E}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 16500

variable [DecidableEq α] (r : Retained L) (size : 3 ≤ a) {G : Finset V.Names}
    (old : V.zero ∈ G) (A : Finset α) (start : ∀ x ∈ A, V.label x ∈ G)
include r size old start

theorem grow (h : ℕ) :
    ∃ (S : Finset V.Names) (U : Finset α), S.card ≤ h ∧
      Table.uncovered U ≤ Table.uncovered A ^ (2^h) ∧
      ∀ y ∈ U, ∃ R : Finset (V.Strip a), R.card ≤ h ∧ Forces L (G ∪ S) R (V.label y) := by
  letI : Nonempty α := ⟨V.H.present.choose⟩
  induction h with
  | zero =>
    refine ⟨∅,A,by simp,by simp,fun y hy => ⟨∅,by simp,?_⟩⟩
    exact fun _ z _ => z _ (mem_union_left _ (start y hy))
  | succ h ih =>
    obtain ⟨S,U,few,bd,w⟩ := ih
    obtain ⟨x,e⟩ := P.square U
    refine ⟨insert (V.label x) S,P.grow U x,(card_insert_le _ _).trans (Nat.succ_le_succ few),
      ?_,?_⟩
    · rw [pow_succ (2:ℕ),pow_mul]
      exact e.trans (pow_le_pow_left₀ (by unfold Table.uncovered; positivity) bd _)
    have sub : G ∪ S ⊆ G ∪ insert (V.label x) S := union_subset_union (Subset.refl _) (subset_insert _ _)
    intro y hy
    rcases mem_union.mp hy with t|new
    · obtain ⟨R,b,u⟩ := w _ t
      exact ⟨R,b.trans (Nat.le_succ _),fun v z h => u v (fun _ hi => z _ (sub hi)) h⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp new
    obtain ⟨R,b,f⟩ := w _ hu
    obtain ⟨j,l⟩ := edge r size .product x u
    refine ⟨insert j R,(card_insert_le _ _).trans (Nat.succ_le_succ b),?_⟩
    intro v z t
    exact l v (z _ (mem_union_left _ old)) (z _ (mem_union_right _ (mem_insert_self _ _)))
      (f v (fun _ hi => z _ (sub hi)) (fun _ hi => t _ (mem_insert_of_mem hi)))
      (t _ (mem_insert_self _ _))

end QIso.FibreTrail

