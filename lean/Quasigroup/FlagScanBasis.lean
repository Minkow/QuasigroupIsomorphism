import Quasigroup.FlagScanDeck

/-! Obtain a basis from the given point order, with its concrete length. The abstract basis is used only to prove correctness of the extracted list. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

namespace Deck
variable (A : Deck V)

def vectors :=
  letI := A.dec
  letI := A.present
  let B := BlockScan.greedy A.entries
  A.entries.filter fun x => decide (x ∈ B)

theorem distinct : A.vectors.Nodup := List.Nodup.filter _ A.once

theorem chosen :
    letI := A.dec
    letI := A.present
    Set.range A.vectors.get = (BlockScan.greedy A.entries : Set V) := by
  letI := A.dec
  letI := A.present
  ext x
  rw [Set.mem_range,←List.mem_iff_get]
  simp only [vectors,List.mem_filter,A.all,true_and,decide_eq_true_eq,Finset.mem_coe]

theorem spans (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    ⊤ ≤ span (ZMod p) (Set.range A.vectors.get) := by
  letI := A.dec
  letI := A.present
  rw [A.chosen,BlockScan.greedy_span]
  exact fun x _ => subset_span (List.mem_toFinset.mpr (A.all x))

theorem free (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    LinearIndependent (ZMod p) A.vectors.get := by
  letI := A.dec
  letI := A.present
  have h : LinearIndepOn (ZMod p) id (Set.range A.vectors.get) := by
    rw [A.chosen]
    exact BlockScan.free p _
  exact LinearIndependent.comp h (Set.rangeFactorization A.vectors.get)
    (fun _ _ e => (List.nodup_iff_injective_get.mp A.distinct) (congrArg Subtype.val e))

noncomputable def basis (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :=
  Module.Basis.mk (A.free p) (A.spans p)

theorem basis_eq (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    ⇑(A.basis p) = A.vectors.get := Module.Basis.coe_mk _ _

theorem length (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    A.vectors.length = finrank (ZMod p) V := by
  rw [finrank_eq_card_basis (A.basis p),Fintype.card_fin]

end Deck

end QIso.FlagScan

