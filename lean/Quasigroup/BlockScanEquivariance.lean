import Quasigroup.BlockScanParts

/-! All choices of root vector move with the group action. This gives an actual permutation on the computed parts and transitivity on their spans. -/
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

namespace Frame
variable (F : Frame p G L)
include F

omit [Fintype V] in
theorem move_side (g : G) (s : Split p L.toFinset A) :
    Split p L.toFinset (send g A) := by simpa only [F.motion] using s.motion g

omit [Fintype V] in
theorem move_point (g : G) (m : x ∈ L.toFinset) : g • x ∈ L.toFinset := by
  rw [←F.motion g]
  exact (send_mem g).mpr m

theorem move_cell (g : G) (m : x ∈ L.toFinset) : send g (cell L x) = cell L (g • x) := by
  apply Finset.Subset.antisymm
  · have h := F.move_side g⁻¹ (admissible F.nz p (g • x))
    have a : x ∈ send g⁻¹ (cell L (g • x)) := by
      simpa only [inv_smul_smul] using (send_mem g⁻¹).mpr (self (F.move_point g m))
    intro y k
    obtain ⟨z,d,rfl⟩ := Finset.mem_image.mp k
    obtain ⟨b,c,t⟩ := Finset.mem_image.mp (least F.nz h a d)
    rw [←t,smul_inv_smul]
    exact c
  · exact least F.nz (F.move_side g (admissible F.nz p x)) ((send_mem g).mpr (self m))

theorem next (g : G) (i : Label L) : send g i.val ∈ parts L := by
  obtain ⟨x,m,rfl⟩ := witness i
  exact Finset.mem_image.mpr ⟨g • x,F.move_point g m,(F.move_cell g m).symm⟩

def perm (g : G) : Equiv.Perm (Label L) where
  toFun i := ⟨send g i.val,F.next g i⟩
  invFun i := ⟨send g⁻¹ i.val,F.next g⁻¹ i⟩
  left_inv i := Subtype.ext (send_inv g i.val)
  right_inv i := Subtype.ext (by simpa only [inv_inv] using send_inv g⁻¹ i.val)

theorem carried (g : G) (i : Label L) (m : x ∈ block p i) : g • x ∈ block p (F.perm g i) :=
  send_span g m

theorem moves (i j : Label L) : ∃ g : G, F.perm g i = j := by
  obtain ⟨x,m,rfl⟩ := witness i
  obtain ⟨y,k,rfl⟩ := witness j
  obtain ⟨g,rfl⟩ := F.trans _ m _ k
  exact ⟨g,Subtype.ext (F.move_cell g m)⟩

end Frame

end QIso.BlockScan

