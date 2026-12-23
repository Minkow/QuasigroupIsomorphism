import Quasigroup.FlagScanVisible

/-! To act on the model of a block, transport to the block, apply the stabilizer element, and transport back. The coordinate projection is the identity on these pure vectors. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


open BlockScan
namespace Visible
variable [DecidableEq V] [Fintype V] {L : List V} {x : V}
    (F : Frame p G L) (m : x ∈ L.toFinset) (T : List G)
    (hits : ∀ i : Label L, route T x i • x ∈ i.val)

theorem intrinsic (g : G) (i : Label L) :
    F.perm g i = (F.layout m T hits).perm g i :=
  unique (B := F.layout m T hits) (g := g) (F.perm g) (fun y j a =>
    (F.support m T hits (g • y) (F.perm g j)).mpr
      (F.carried g j ((F.support m T hits y j).mp a))) i

theorem formula (i : Label L) (g : (F.layout m T hits).stabilizer i)
    (v : space p (tag m)) :
    (show space p (tag m) from Local.applyAt (F.layout m T hits) i g v).val =
      (route T x i)⁻¹ • (g.val • (route T x i • v.val)) := by
  let r := route T x i
  let y := r • v.val
  have a : y ∈ block p i := by
    have s : y ∈ space p i := (F.shift r (tag m) i (F.routed m T hits i) v).property
    rw [space_eq] at s
    exact s
  have b : (F.layout m T hits).coord y i = v := by
    apply Subtype.ext
    change (F.chartAt m T hits y i).val = v.val
    rw [F.forward,F.on_self i a]
    exact inv_smul_smul r v.val
  have t : F.perm g.val i = i := (intrinsic F m T hits _ _).trans g.property
  have c : g.val • y ∈ block p i := by
    have q := F.carried g.val i a
    rw [t] at q
    exact q
  have e := Local.coordinate (F.layout m T hits) i g y
  rw [b] at e
  rw [e]
  change (F.chartAt m T hits (g.val • y) i).val = _
  rw [F.forward,F.on_self i c]

def moveAt (i : Label L) (g : (F.layout m T hits).stabilizer i)
    (v : space p (tag m)) : space p (tag m) :=
  let r := route T x i
  ⟨r⁻¹ • (g.val • (r • v.val)),by
    rw [←formula F m T hits i g v]
    exact (Local.applyAt (F.layout m T hits) i g v).property⟩

end Visible
end QIso.FlagScan

