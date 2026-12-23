import Quasigroup.BatchSeedCorrect
import Quasigroup.RowGenerators

/-! Choose roots from the requested class only. In the permanent class the list is empty. All bounds use the actual size of the old subtable. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSeed
open Glue Grow Finset
universe u v w t
variable {α : Type u} [Fintype α] {P : Table α} (V : Family P)
  {k : ℕ}
set_option maxHeartbeats 2300000

def listing (i : V.Names) := (univ.filter (fun x => V.label x = i)).toList
def one (i : V.Names) := scan P V.H.S (listing V i)
def roots (i : V.Names) := (one V i).roots.toFinset

theorem listed (i : V.Names) (x : α) : x ∈ listing V i ↔ x ∈ V.part i := by
  simp [listing,Family.part]

theorem valid (i : V.Names) : Valid P V.H.S (listing V i) (one V i) := correct _ _ _

theorem present (i : V.Names) {x : α} (r : x ∈ roots V i) : V.label x = i :=
  (listed V i x).mp ((valid V i).inside x (List.mem_toFinset.mp r))

theorem fresh (i : V.Names) {x : α} (r : x ∈ roots V i) : x ∉ V.H.S :=
  (valid V i).outside x (List.mem_toFinset.mp r)

theorem zero : roots V V.zero = ∅ :=
  eq_empty_iff_forall_notMem.mpr (fun x r => fresh V _ r ((V.at_zero x).mp (present V _ r)))

omit [Fintype α] in
theorem split (i : V.Names) : V.row {i} = ↑V.H.S ∪ V.part i := by
  ext x
  exact or_congr Iff.rfl Finset.mem_singleton

theorem generated (i : V.Names) :
    P.gen (↑V.H.S ∪ ↑(roots V i)) = P.gen (V.row {i}) := by
  rw [split]
  exact (valid V i).gen (listed V i)

abbrev Cap (k : ℕ) := ∀ x, Small P ↑V.H.S V.E (2^k * V.H.S.card) x

theorem few (h : Cap V k) (i : V.Names) :
    (roots V i).card ≤ k ∧ (one V i).fills ≤ k+1 := by
  have p : (P.gen (↑V.H.S ∪ V.part i)).ncard ≤ 2^k*V.H.S.card := by
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
    rw [V.part_eq]
    exact h x
  have t := (valid V i).bound (listed V i) V.H.positive p
  exact ⟨(List.toFinset_card_of_nodup (valid V i).distinct).trans_le t.1,t.2⟩
end QIso.BatchSeed

