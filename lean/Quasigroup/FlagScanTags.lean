import Quasigroup.FlagScanBasis

/-! Concatenate the ordered lists of block labels for all constituents, retaining the original constituent indices. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

namespace Deck
variable {I : Type u} {X : I → Type u} (A : Deck I) (B : ∀ i, Deck (X i))

def sigma : Deck (Σ i, X i) :=
  letI := A.dec
  letI : ∀ i, DecidableEq (X i) := fun i => (B i).dec
  ofList (A.entries.flatMap fun i => (B i).entries.map (Sigma.mk i)) (by
    rintro ⟨i,x⟩
    exact List.mem_flatMap.mpr ⟨i,A.all _,List.mem_map.mpr ⟨x,(B i).all _,rfl⟩⟩)
end Deck

end QIso.FlagScan
