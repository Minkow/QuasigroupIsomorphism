import Quasigroup.BlockScanChoice

/-! Given a list of all vectors and generators for an irreducible action, return a finest layout. No structural classification, enumeration of group elements, or oracle for a decomposition is needed. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

variable {G : Type u} [Group G] [DistribMulAction G V]
    {L : List V} {C : Finset V}

open Short CyclicScan
variable [Fintype V]

variable (S : List G) (U : List V)

variable [Finite G] [Nontrivial V] (all : ∀ x, x ∈ U) (gen : groupOf S = ⊤)
    (irr : ¬ Reducible (⊤ : Subgroup G) p V)

include gen in
omit [Nontrivial V] in
theorem origin (x : V) : x ∈ (points S x).toFinset :=
  (points_iff gen).mpr ⟨1,one_smul ..⟩

def solve : Finest.Layout p G V :=
  let x := start S U
  let F := frame gen irr (best S U all).1
  F.layout (origin S gen x) (tour S x) reaches

theorem count : (solve S U all gen irr).width = score S (start S U) :=
  Frame.layout_width _ _ _ _

theorem finest : (solve S U all gen irr).Finest := by
  intro D
  rw [count]
  exact beats S U all gen irr D

omit [Finite G] [Nontrivial V] in
theorem bounds (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    (trials S U).length ≤ U.length ∧
    ∀ x : V, (points S x).length ≤ Fintype.card V ∧
      (greedy (points S x)).powerset.card ≤ Fintype.card V ∧
      (catalog (points S x)).card ≤ Fintype.card V := by
  refine ⟨work S U,fun x => ⟨?_,masks p _,catalog_count p _⟩⟩
  exact (List.Nodup.length_le_card (Records.distinct S (Fintype.card V) x))

end QIso.BlockScan

