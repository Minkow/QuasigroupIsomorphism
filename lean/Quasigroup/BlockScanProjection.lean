import Quasigroup.BlockScanRead

/-! The computed component is a prime-field linear projection. It acts as the identity on its own block and vanishes on every other block. -/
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

theorem on_self (i : Label L) (m : x ∈ block p i) : component i x = x :=
  F.value i m (by rw [sub_self]; exact zero_mem _)

theorem off_self (i : Label L) (m : x ∈ rest p i) : component i x = 0 :=
  F.value i (zero_mem _) (by rwa [sub_zero])

theorem away (i j : Label L) (d : j ≠ i) : block p j ≤ rest p i := by
  apply span_mono
  intro z m
  exact Finset.mem_sdiff.mpr ⟨points_in j m,fun k =>
    d ((F.unique j m).symm.trans (F.unique i k))⟩

theorem vanishes (i j : Label L) (d : j ≠ i) (m : x ∈ block p j) :
    component i x = 0 :=
  F.off_self i (F.away i j d m)

def axis (i : Label L) : V →ₗ[ZMod p] V where
  toFun := component i
  map_add' x y := by
    obtain ⟨a,b⟩ := F.read i x
    obtain ⟨c,d⟩ := F.read i y
    apply F.value i (add_mem a c)
    rw [add_sub_add_comm]
    exact add_mem b d
  map_smul' a x := by
    obtain ⟨m,n⟩ := F.read i x
    apply F.value i ((block p i).smul_mem a m)
    rw [←smul_sub]
    exact (rest p i).smul_mem a n

theorem axis_value (i : Label L) (x : V) : F.axis i x = component i x := rfl

theorem sum_on_block (x : V) (i : Label L) (h : x ∈ block p i) :
    ∑ j : Label L, F.axis j x = x := by
  rw [Finset.sum_eq_single i]
  · exact F.on_self i h
  · exact fun j _ ne => F.vanishes _ _ ne.symm h
  · simp

theorem reassemble (x : V) : ∑ i : Label L, component i x = x := by
  simp only [← F.axis_value]
  have h : x ∈ span (ZMod p) (L.toFinset : Set V) := by rw [F.spans]; trivial
  induction h using span_induction with
  | mem x m => exact F.sum_on_block _ (tag m) (subset_span (tagged m))
  | zero => simp
  | add x y _ _ a b => simp only [map_add,Finset.sum_add_distrib,a,b]
  | smul k x _ a => simp only [map_smul,←Finset.smul_sum,a]

end Frame

end QIso.BlockScan

