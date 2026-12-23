import Quasigroup.BlockScanGreedy

/-! Splitting sets are the sides of direct sums respected by all the points of a configuration. Their intersections are splitting sets. Only a spanning subset is needed to recover them. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

def Split (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (O A : Finset V) :=
  A ⊆ O ∧ Disjoint (span (ZMod p) (A : Set V)) (span (ZMod p) (↑(O \ A) : Set V))

theorem whole (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (O : Finset V) :
    Split p O O := by simp [Split]

theorem Split.other (t : Split p O A) : Split p O (O \ A) := by
  refine ⟨Finset.sdiff_subset, t.2.symm.mono_right (span_mono ?_)⟩
  intro x h
  obtain ⟨m,k⟩ := Finset.mem_sdiff.mp h
  exact by_contra fun j => k (Finset.mem_sdiff.mpr ⟨m,j⟩)

theorem Split.meet (s : Split p O A) (t : Split p O B) : Split p O (A ∩ B) := by
  have parts : O \ (A ∩ B) = (O \ A) ∪ (A \ B) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union]
    have v : x ∈ A → x ∈ O := fun h => s.1 h
    tauto
  refine ⟨Finset.inter_subset_left.trans s.1,Submodule.disjoint_def.mpr ?_⟩
  intro x m k
  rw [parts,Finset.coe_union,span_union] at k
  obtain ⟨a,y,b,z,rfl⟩ := mem_sup.mp k
  have i : a+b ∈ span (ZMod p) (A : Set V) :=
    span_mono (Finset.coe_subset.mpr Finset.inter_subset_left) m
  have j : b ∈ span (ZMod p) (A : Set V) :=
    span_mono (Finset.coe_subset.mpr Finset.sdiff_subset) z
  have e : a = 0 := Submodule.disjoint_def.mp s.2 _ (by simpa using sub_mem i j) y
  rw [e,zero_add] at m ⊢
  exact Submodule.disjoint_def.mp t.2 _
    (span_mono (Finset.coe_subset.mpr Finset.inter_subset_right) m)
    (span_mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff s.1 (Finset.Subset.refl B))) z)

theorem Split.points (s : Split p O A) (nz : 0 ∉ O) (m : x ∈ O)
    (k : x ∈ span (ZMod p) (A : Set V)) : x ∈ A := by
  by_contra n
  have e := Submodule.disjoint_def.mp s.2 x k (subset_span (Finset.mem_sdiff.mpr ⟨m,n⟩))
  exact nz (e ▸ m)

end QIso.BlockScan

