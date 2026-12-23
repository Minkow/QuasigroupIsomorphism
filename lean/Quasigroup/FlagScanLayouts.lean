import Quasigroup.FlagScanBuild

/-! Compute a finest layout on each irreducible factor of the actual joint image. No layout is chosen by an existential proof. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

variable {S : List G} (gen : groupOf S = ⊤)
  (A : Equipped p G V)
namespace Equipped

def imageKeys (S : List G) := S.map A.flag.changeGroup

include gen in
theorem generates : groupOf (A.imageKeys S) = ⊤ := by
  rw [imageKeys,Sims.project,gen,Subgroup.map_top_of_surjective _ A.flag.full]

variable [Finite G]

def layouts (gen : groupOf S = ⊤) (i : A.flag.I) :
    Layout p A.flag.W (A.flag.piece i).V :=
  letI : DecidableEq (A.flag.piece i).V := (A.layer i).dec
  letI : Fintype (A.flag.piece i).V := (A.layer i).present
  BlockScan.solve (A.imageKeys S) (A.layer i).entries (A.layer i).all
    (A.generates gen) (A.flag.piece i).irr

theorem finest (i : A.flag.I) : (A.layouts gen i).Finest := by
  letI : DecidableEq (A.flag.piece i).V := (A.layer i).dec
  letI : Fintype (A.flag.piece i).V := (A.layer i).present
  exact BlockScan.finest (V := (A.flag.piece i).V) (A.imageKeys S) (A.layer i).entries (A.layer i).all
    (A.generates gen) (A.flag.piece i).irr

theorem original [FiniteDimensional (ZMod p) V] :
    ∑ i, (A.layouts gen i).width * finrank (ZMod p) (A.layouts gen i).U =
      finrank (ZMod p) V := by
  rw [←A.flag.dimension]
  exact Finset.sum_congr rfl (fun i _ => (A.layouts gen i).volume.symm)

end Equipped

end QIso.FlagScan

