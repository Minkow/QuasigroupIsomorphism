import Quasigroup.BlockLabels
import Mathlib.Data.List.Dedup

/-! Use the input order for deterministic block lists. Only block
names are deduplicated. Repeated input positions are harmless. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

def listBlocks (U : List X) (R : Finset (X × X)) :=
  (U.map (piece U.toFinset R)).dedup

def inBlock (U : List X) (B : Finset X) := U.filter fun x => decide (x ∈ B)

def pieces (U : List X) (R : Finset (X × X)) := (listBlocks U R).map (inBlock U)

variable {U : List X}

theorem listed (U : List X) (R : Finset (X × X)) :
    (listBlocks U R).toFinset = blocks U.toFinset R := by
  ext B
  simp only [listBlocks,List.mem_toFinset,List.mem_dedup,List.mem_map,blocks,Finset.mem_image]

theorem retained {B : Finset X} (m : B ∈ blocks U.toFinset R) :
    (inBlock U B).toFinset = B := by
  ext x
  simp only [inBlock,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp (fun h => List.mem_toFinset.mp (block_subset ⟨B,m⟩ h))

theorem listed_piece {V : List X} (h : V ∈ pieces U R) : V.toFinset ∈ blocks U.toFinset R := by
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
  have m := List.mem_toFinset.mpr hB
  rw [listed] at m
  rwa [retained m]

theorem before {V : List X} (h : V ∈ pieces U R) : V.Sublist U := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact List.filter_sublist

theorem weight_list (U : List X) (R : Finset (X × X)) (e : ℕ) :
    ((pieces U R).map (fun V => V.toFinset.card ^ e)).sum =
      ∑ B ∈ blocks U.toFinset R, B.card ^ e := by
  rw [pieces,List.map_map,←List.sum_toFinset _ (show (listBlocks U R).Nodup from
    List.nodup_dedup _),listed]
  apply sum_congr rfl
  intro B h
  exact congrArg (fun t : Finset X => t.card ^ e) (retained h)

theorem pieces_cover (part : Partition S U.toFinset R) (x : X) :
    x ∈ U ↔ ∃ V ∈ pieces U R, x ∈ V := by
  constructor
  · intro hx
    have h := List.mem_toFinset.mpr hx
    let B := label R (⟨x,h⟩ : ↥U.toFinset)
    have named : B.val ∈ listBlocks U R := List.mem_toFinset.mp ((listed U R).symm ▸ B.property)
    refine ⟨_,List.mem_map.mpr ⟨_,named,rfl⟩,List.mem_toFinset.mp ?_⟩
    rw [retained B.property]
    exact (part.fiber ⟨x,h⟩ B).mpr rfl
  rintro ⟨_,m,h⟩
  exact (before m).subset h

end QIso.Soluble
