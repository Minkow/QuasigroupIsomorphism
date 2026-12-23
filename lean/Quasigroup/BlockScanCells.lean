import Quasigroup.BlockScanCatalog

/-! The definition of slice is deliberately elaborated before Fintype V. This keeps the bounded quantifier on the catalog, avoiding the power set of the vector space. Intersect all admissible sides containing a point. The resulting set is itself admissible. These least sides form a partition independent of the spanning list and its order. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

variable {L : List V} {C : Finset V}

def slice (O : Finset V) (D : Finset (Finset V)) (x : V) :=
  O.filter fun y => ∀ C ∈ D, x ∈ C → y ∈ C

theorem slice_split {D : Finset (Finset V)} (good : ∀ C ∈ D, Split p O C) :
    Split p O (slice O D x) := by
  induction D using Finset.induction_on with
  | empty => simpa [slice] using whole p O
  | @insert A D _ ih =>
    have ok := ih (fun C m => good C (Finset.mem_insert_of_mem m))
    by_cases h : x ∈ A
    · have eq : slice O (insert A D) x = slice O D x ∩ A := by
        ext y
        simp only [slice,Finset.mem_filter,Finset.mem_inter,Finset.forall_mem_insert,h]
        tauto
      rw [eq]
      exact ok.meet (good _ (Finset.mem_insert_self ..))
    · simpa [slice,h] using ok

omit [AddCommGroup V] in
theorem slice_mem {D : Finset (Finset V)} :
    y ∈ slice O D x ↔ y ∈ O ∧ ∀ C ∈ D, x ∈ C → y ∈ C :=
  Finset.mem_filter

variable [Fintype V]
def cell (L : List V) := slice L.toFinset (catalog L)

theorem self (m : x ∈ L.toFinset) : x ∈ cell L x :=
  slice_mem.mpr ⟨m,fun _ _ k => k⟩

theorem in_list (m : y ∈ cell L x) : y ∈ L.toFinset := (slice_mem.mp m).1

variable (nz : 0 ∉ L.toFinset)
include nz

theorem admissible (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (x : V) :
    Split p L.toFinset (cell L x) :=
  slice_split (fun _ h => (catalog_iff p L nz).mp h)

theorem least (t : Split p L.toFinset C) (h : x ∈ C) : cell L x ⊆ C :=
  fun _ m => (slice_mem.mp m).2 _ ((catalog_iff p L nz).mpr t) h

theorem same (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (m : x ∈ L.toFinset) (h : y ∈ cell L x) : cell L y = cell L x := by
  refine Finset.Subset.antisymm (least nz (admissible nz p _) h) (least nz (admissible nz p _) ?_)
  by_contra no
  have a := least nz (admissible nz p y).other (Finset.mem_sdiff.mpr ⟨m,no⟩)
  exact (Finset.mem_sdiff.mp (a h)).2 (self (in_list h))

end QIso.BlockScan

