import Quasigroup.NameCacheScan

/-! Keep the old label as a tag and list the three sets of completions. This gives at most one plus three times the order entries per output. -/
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
open NameLift NameBoard NameRounds Geometry Outline
variable {α V : Type u} [Fintype α] {P : Table α} (A : Profile P V) (j : ℕ)

def sparse (x : α) : Finset (More (Index A j)) :=
  insert (.inl (label A j x)) ((marks A j x).image Sum.inr)

theorem tag (x : α) (i : Index A j) :
    Sum.inl i ∈ sparse A j x ↔ label A j x = i := by
  simp [sparse,eq_comm]

theorem record (x : α) (w : Code (relation A j)) :
    Sum.inr w ∈ sparse A j x ↔ w ∈ observe P ↑A.H.S (relation A j) x := by
  simpa [sparse] using occurs A j x w

theorem dense_eq (x : α) (s : Set (More (Index A j)))
    (t : ∀ i, Sum.inl i ∈ s ↔ label A j x = i)
    (r : ∀ w, Sum.inr w ∈ s ↔ w ∈ observe P ↑A.H.S (relation A j) x) :
    sparse A j x = writeRow s := by
  ext a
  rw [NameRounds.entry]
  cases a with
  | inl i => exact (tag A j x i).trans (t i).symm
  | inr w => exact (record A j x w).trans (r w).symm

theorem sparse_count (x : α) : (sparse A j x).card ≤ 3 * Fintype.card α + 1 :=
  (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (mark_count A j x)) 1)
end QIso.NameCache

