import Quasigroup.FlagScanSystem
import Quasigroup.FlagScanData
import Quasigroup.FlagScanTags
import Quasigroup.FlagScanCache

/-! From a computed series to all the permutation and vector tables needed by the simultaneous test. The input generator list determines every action in the bundle. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford
structure Bundle (p : ℕ) [Fact p.Prime] (W : Type u) [Group W] where
  I : Type u
  [fin : Fintype I]
  F : Family.{u,u,u} W I p
  points : ∀ i w, F.act w i = i ↔ w ∈ F.stab i
  order : Deck I
  axes : ∀ i, Deck (F.Q i).X

attribute [instance] Bundle.fin
namespace Equipped
variable (A : Equipped p G V) [Finite G] {S : List G} (gen : groupOf S = ⊤)

abbrev Sheet (i : A.flag.I) :=
  Σ D : Layout p A.flag.W (A.flag.piece i).V, Visible D

@[noinline] def sheets : Deck.Table A.Sheet :=
  A.order.cache (Y := A.Sheet) fun i => ⟨A.layouts gen i,A.display gen i⟩

theorem chosen (i : A.flag.I) : ((A.sheets gen).get i).1.Finest := by
  rw [sheets, Deck.cache_eq]
  exact A.finest gen i

def bundle : Bundle p A.flag.W :=
  let T := (A.sheets gen).get
  let D := fun i => (T i).1
  let H := fun i => (T i).2
  { I := System.Tags A.flag.piece D
    F := System.family A.flag.piece D H A.flag.joint_faith (A.chosen gen)
    points := System.at_tag _ _ _
    order := A.order.sigma (X := fun i => (D i).I) (fun i => (H i).labels)
    axes := fun i => (H i.fst).vectors }

theorem volume : ∑ i, ((A.bundle gen).F.Q i).a = finrank (ZMod p) V :=
  (System.volume A.flag.piece (fun i => ((A.sheets gen).get i).1) (fun i => ((A.sheets gen).get i).2)
    A.flag.joint_faith (A.chosen gen)).trans A.flag.dimension

end Equipped

end QIso.FlagScan
