import Quasigroup.BlockScanOrbit

/-! Each part is a genuine set of orbit points. Its span is independent of all other parts together. The block decomposition therefore holds before any choices of coordinates. -/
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

def parts (L : List V) := L.toFinset.image (cell L)
abbrev Label (L : List V) := ↥(parts L)

def tag (h : x ∈ L.toFinset) : Label L := ⟨cell L x,Finset.mem_image_of_mem _ h⟩

theorem tagged (h : x ∈ L.toFinset) : x ∈ (tag h).val := self h

theorem witness (i : Label L) : ∃ x, ∃ h : x ∈ L.toFinset, tag h = i := by
  obtain ⟨x,h,e⟩ := Finset.mem_image.mp i.property
  exact ⟨x,h,Subtype.ext e⟩

theorem points_in (i : Label L) : i.val ⊆ L.toFinset := by
  obtain ⟨_,h,rfl⟩ := witness i
  exact fun _ m => in_list m

noncomputable def block (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (i : Label L) :=
  span (ZMod p) (i.val : Set V)

namespace Frame
variable (F : Frame p G L)
include F

theorem unique (i : Label L) (h : x ∈ i.val) : tag (points_in i h) = i := by
  obtain ⟨y,k,rfl⟩ := witness i
  exact Subtype.ext (same F.nz p k h)

theorem side (i : Label L) : Split p L.toFinset i.val := by
  obtain ⟨x,m,rfl⟩ := witness i
  exact admissible F.nz p x

theorem indep : iSupIndep (block (L := L) p) := by
  rw [iSupIndep_def]
  intro i
  apply (F.side i).2.mono_right
  refine iSup_le (fun j => iSup_le (fun ne => span_mono ?_))
  intro x k
  exact Finset.mem_sdiff.mpr ⟨points_in j k,fun m =>
    ne ((F.unique j k).symm.trans (F.unique i m))⟩

theorem top : ⨆ i : Label L, block p i = ⊤ := by
  apply top_unique
  rw [←F.spans]
  exact span_le.mpr (fun x h => (le_iSup (block p) (tag h)) (subset_span (tagged h)))

theorem nonzero (i : Label L) : Nontrivial (block p i) := by
  obtain ⟨x,m,rfl⟩ := witness i
  have a : x ∈ block p (tag m) := subset_span (tagged m)
  exact ⟨⟨⟨x,a⟩,0,fun e => F.nz ((show x = 0 from congrArg Subtype.val e) ▸ m)⟩⟩

end Frame

end QIso.BlockScan

