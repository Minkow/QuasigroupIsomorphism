import Quasigroup.BlockScanCompare

/-! For any permuted decomposition one orbit in the scan has at least as many parts as the decomposition. Maximality needs no enumeration of group elements or direct sums. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockScan
open Module Submodule CyclicScan Short
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V] (D : Finest.Layout p G V)
  {x : V} {O : Finset V} {L : List V}
set_option maxHeartbeats 460000

variable [DecidableEq V] [Fintype V]

theorem refines (nz : 0 ∉ L.toFinset) (pure : ∀ y ∈ L.toFinset, ∃ j, Only D y j)
    (each : ∀ i, ∃ z ∈ L.toFinset, Only D z i) : D.width ≤ (parts L).card := by
  choose z hz only using each
  let f : D.I → Label L := fun i => tag (hz i)
  have inject : Function.Injective f := by
    intro i j e
    have a : z j ≠ 0 := fun k => nz (k ▸ hz j)
    have t := screens D pure j
    have w : z j ∈ screen D L.toFinset j :=
      Finset.mem_filter.mpr ⟨hz j,unique_support D (only j) a⟩
    have r : z i ∈ (f j).val := e ▸ (show z i ∈ (f i).val from tagged (hz i))
    have k := (Finset.mem_filter.mp (least nz t w r)).2
    exact by_contra fun m => k (only i j (Ne.symm m))
  exact (Fintype.card_le_of_injective f inject).trans_eq (Fintype.card_coe _)

theorem realizes [Finite G] {S : List G} (gen : groupOf S = ⊤)
    (irr : ¬ Reducible (⊤ : Subgroup G) p V) :
    ∃ x : V, x ≠ 0 ∧ D.width ≤ (parts (points S x)).card := by
  obtain ⟨x,nx,i,h⟩ := source D
  have F := frame gen irr nx
  refine ⟨x,nx,refines D F.nz ?_ ?_⟩
  · intro y t
    obtain ⟨g,rfl⟩ := (points_iff gen).mp t
    exact ⟨D.perm g i,travels D h g⟩
  · intro j
    obtain ⟨g,e⟩ := Finest.transitive D.coord D.maps irr i j
    exact ⟨g • x,(points_iff gen).mpr ⟨g,rfl⟩,e ▸ travels D h g⟩

end QIso.BlockScan

