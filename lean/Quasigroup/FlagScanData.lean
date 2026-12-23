import Quasigroup.FlagScanConjugate

/-! Produce the label and vector lists of the computed decomposition, and use its direct action on orbit parts in place of an existential permutation. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open BlockScan
namespace Visible
variable [DecidableEq V] [Fintype V] {L : List V}

def labelsOf (L : List V) : Deck (Label L) :=
  let f := fun x : {z // z ∈ L} => tag (L := L) (List.mem_toFinset.mpr x.property)
  Deck.ofList (L.attach.map f) (fun i => by
    obtain ⟨x,h,rfl⟩ := witness i
    exact List.mem_map.mpr ⟨⟨x,List.mem_toFinset.mp h⟩,List.mem_attach ..,rfl⟩)

def vectorsOf (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (A : Deck V) (i : Label L) :
    Deck (BlockScan.space p i) :=
  letI : DecidablePred (· ∈ BlockScan.space p i) := inTable (hull i.val)
  A.below _

def display (A : Deck V) (F : Frame p G L) {x : V} (m : x ∈ L.toFinset)
    (T : List G) (hits : ∀ i : Label L, route T x i • x ∈ i.val) :
    Visible (F.layout m T hits) where
  labels := labelsOf L
  vectors := vectorsOf p A (tag m)
  act := F.perm
  acts := intrinsic F m T hits
  move := moveAt F m T hits
  agrees i g v := Subtype.ext (formula F m T hits i g v).symm

end Visible

namespace Equipped
variable [Finite G] (A : Equipped p G V) {S : List G}

def display (gen : groupOf S = ⊤) (i : A.flag.I) : Visible (A.layouts gen i) :=
  letI : DecidableEq (A.flag.piece i).V := (A.layer i).dec
  letI : Fintype (A.flag.piece i).V := (A.layer i).present
  let T := A.imageKeys S
  let U : List (A.flag.piece i).V := (A.layer i).entries
  let x := start T U
  let F := frame (A.generates gen) (A.flag.piece i).irr
    (best T U (A.layer i).all).1
  Visible.display (V := (A.flag.piece i).V) (A.layer i) F (origin T (A.generates gen) x)
    (BlockScan.tour T x) (reaches (V := (A.flag.piece i).V))

end Equipped

end QIso.FlagScan

