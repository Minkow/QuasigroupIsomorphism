import Quasigroup.FlagScanQuotient

/-! An ordered enumeration with decidable equality. Subspaces inherit the old order, quotient enumeration removes duplicates, and disjoint sums concatenate the two lists. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

structure Deck (X : Type u) where
  dec : DecidableEq X
  entries : List X
  all : ∀ x, x ∈ entries
  once : entries.Nodup

namespace Deck
variable {X Y : Type u}

def present (B : Deck X) : Fintype X :=
  letI := B.dec
  Fintype.ofList _ B.all

def ofList [DecidableEq X] (L : List X) (full : ∀ x, x ∈ L) : Deck X where
  dec := inferInstance
  entries := L.dedup
  all x := List.mem_dedup.mpr (full x)
  once := List.nodup_dedup _

theorem size [Fintype X] (B : Deck X) : B.entries.length = Fintype.card X := by
  letI := B.dec
  have h : B.entries.toFinset = Finset.univ := by
    ext x
    simp [B.all]
  rw [←List.toFinset_card_of_nodup B.once,h,Finset.card_univ]

def sum (B : Deck X) (C : Deck Y) : Deck (X ⊕ Y) :=
  letI := B.dec
  letI := C.dec
  ofList (B.entries.map Sum.inl ++ C.entries.map Sum.inr) (by
    rintro (x|y)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,B.all _,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨y,C.all _,rfl⟩))

variable (A : Deck V) (D : Submodule (ZMod p) V) [DecidablePred (· ∈ D)]

def below : Deck ↥D :=
  letI := A.dec
  let L := A.entries.filter fun x => decide (x ∈ D)
  have t : ∀ x ∈ L, x ∈ D := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  ofList (L.attachWith (· ∈ D) t) (fun x =>
    (List.mem_attachWith t x).mpr (List.mem_filter.mpr ⟨A.all _,decide_eq_true x.property⟩))

def above : Deck (V ⧸ D) :=
  letI := testEq D
  ofList (A.entries.map D.mkQ) (fun y => by
    obtain ⟨x,rfl⟩ := D.mkQ_surjective y
    exact List.mem_map.mpr ⟨x,A.all _,rfl⟩)

end Deck

end QIso.FlagScan

