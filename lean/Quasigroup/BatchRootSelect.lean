import Quasigroup.BatchRootSides

/-! Reuse the root scan on either multiplication. Both tables are on the same named carrier, although the target multiplication may be different. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

variable [Fintype α] (V : Family P) (M : Side α D) (i : V.Names)

def run := BatchSeed.scan M.tab V.H.S (BatchSeed.listing V i)
def roots := (run V M i).roots.toFinset
abbrev Slots := Root V ⊕ ↥(roots V M i)
abbrev Choice := ↥(roots V M i) → α

def source : Slots V M i → α := Sum.elim Subtype.val Subtype.val
def target (r : Choice V M i) : Slots V M i → α := Sum.elim Subtype.val r

theorem valid : BatchSeed.Valid M.tab V.H.S (BatchSeed.listing V i) (run V M i) :=
  BatchSeed.correct _ _ _

theorem selected {x : α} (p : x ∈ roots V M i) : x ∉ V.H.S ∧ V.label x = i :=
  ⟨(valid V M i).outside x (List.mem_toFinset.mp p),
    (BatchSeed.listed V i x).mp ((valid V M i).inside x (List.mem_toFinset.mp p))⟩

theorem covers :
    Set.range (source V M i) = (↑V.H.S : Set α) ∪ ↑(roots V M i) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    rcases y with y|y
    · exact Or.inl ((V.at_zero _).mp y.property)
    exact Or.inr y.property
  rintro (h|h)
  · exact ⟨.inl ⟨x,(V.at_zero _).mpr h⟩,rfl⟩
  exact ⟨.inr ⟨x,h⟩,rfl⟩

theorem inside : Set.range (source V M i) ⊆ part V i := by
  rw [covers,part,BatchSeed.split]
  exact Set.union_subset_union (Set.Subset.refl _) (fun _ h => (selected V M i h).2)

theorem span :
    M.tab.gen (Set.range (source V M i)) = M.tab.gen (part V i) := by
  rw [covers,part,BatchSeed.split]
  exact (valid V M i).gen (BatchSeed.listed V i)

def Cap (k : ℕ) := ∀ i, (roots V M i).card ≤ k

theorem short (h : ∀ x, Small P ↑V.H.S V.E (2^k*V.H.S.card) x) (u : M.tab = P) :
    Cap V M k := by
  intro i
  unfold roots run
  rw [u]
  exact (BatchSeed.few V h i).1

theorem count : (roots V M i).card ≤ Fintype.card α := Finset.card_le_univ _
end QIso.BatchRoot

