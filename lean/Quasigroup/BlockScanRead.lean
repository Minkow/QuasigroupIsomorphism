import Quasigroup.BlockScanEquivariance

/-! Compute the component in a block by testing vector differences against the span of the complementary orbit points. The candidate set always has exactly one member. -/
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

noncomputable def rest (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (i : Label L) :=
  span (ZMod p) (↑(L.toFinset \ i.val) : Set V)

def possible (i : Label L) (x : V) :=
  (hull i.val).filter (fun y => x-y ∈ hull (L.toFinset \ i.val))

def component (i : Label L) (x : V) := ∑ y ∈ possible i x, y

theorem possible_iff (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (i : Label L) :
    y ∈ possible i x ↔ y ∈ block p i ∧ x-y ∈ rest p i := by
  rw [possible,Finset.mem_filter,hull_iff p,hull_iff p]
  rfl

namespace Frame
variable (F : Frame p G L)
include F

theorem cover (i : Label L) : block p i ⊔ rest p i = ⊤ := by
  have s := points_in i
  have t : i.val ∪ (L.toFinset \ i.val) = L.toFinset := Finset.union_sdiff_of_subset s
  rw [block,rest,←span_union,←Finset.coe_union,t,F.spans]

theorem hit (i : Label L) (x : V) : (possible i x).Nonempty := by
  have h : x ∈ block p i ⊔ rest p i := by rw [F.cover]; trivial
  obtain ⟨a,m,b,n,rfl⟩ := mem_sup.mp h
  exact ⟨a,(possible_iff p i).mpr ⟨m,by simpa using n⟩⟩

theorem single (i : Label L) (k : y ∈ possible i x) : possible i x = {y} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨k,?_⟩
  intro v a
  obtain ⟨v1,v2⟩ := (possible_iff p i).mp a
  obtain ⟨y1,y2⟩ := (possible_iff p i).mp k
  have t := (rest p i).sub_mem y2 v2
  rw [sub_sub_sub_cancel_left] at t
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp (F.side i).2 _ (sub_mem v1 y1) t)

theorem read (i : Label L) (x : V) :
    component i x ∈ block p i ∧ x - component i x ∈ rest p i := by
  obtain ⟨v,k⟩ := F.hit i x
  rw [component,F.single i k,Finset.sum_singleton]
  exact (possible_iff p i).mp k

theorem value (i : Label L) (m : y ∈ block p i) (n : x-y ∈ rest p i) :
    component i x = y := by
  rw [component,F.single i ((possible_iff p i).mpr ⟨m,n⟩),Finset.sum_singleton]

end Frame

end QIso.BlockScan

