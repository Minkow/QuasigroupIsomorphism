import Quasigroup.BlockScanCuts

/-! Compress every splitting side to the chosen spanning set and recover the side by taking a span and intersecting with the original points. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

theorem Split.recovers (s : Split p O A) (sub : B ⊆ O)
    (same : span (ZMod p) (B : Set V) = span (ZMod p) (O : Set V)) :
    span (ZMod p) (↑(B ∩ A) : Set V) = span (ZMod p) (A : Set V) := by
  refine le_antisymm (span_mono (Finset.coe_subset.mpr Finset.inter_subset_right))
    (span_le.mpr ?_)
  intro x h
  have k : x ∈ span (ZMod p) (B : Set V) := by rw [same]; exact subset_span (s.1 h)
  have union : B = (B ∩ A) ∪ (B \ A) := by
    ext y
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  rw [union,Finset.coe_union,span_union] at k
  obtain ⟨y,m,z,n,rfl⟩ := mem_sup.mp k
  have b : y ∈ span (ZMod p) (A : Set V) :=
    span_mono (Finset.coe_subset.mpr Finset.inter_subset_right) m
  have u := (span (ZMod p) (A : Set V)).sub_mem (subset_span h) b
  have e := Submodule.disjoint_def.mp s.2 z (by simpa using u)
    (span_mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff sub (Finset.Subset.refl A))) n)
  rwa [e,add_zero]

variable [Fintype V]

def test (O A : Finset V) := decide (A ⊆ O) &&
  decide (hull A ∩ hull (O \ A) ⊆ {0})

theorem test_iff (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    test O A = true ↔ Split p O A := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Split,Submodule.disjoint_def]
  apply and_congr_right
  intro _
  simp only [Finset.subset_iff,Finset.mem_inter,Finset.mem_singleton,hull_iff p,and_imp]

def recover (O T : Finset V) := O ∩ hull T

def catalog (L : List V) :=
  ((greedy L).powerset.image (recover L.toFinset)).filter (fun C => test L.toFinset C)

theorem catalog_iff (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (L : List V)
    (nz : 0 ∉ L.toFinset) : A ∈ catalog L ↔ Split p L.toFinset A := by
  rw [catalog,Finset.mem_filter,test_iff p]
  refine and_iff_right_of_imp ?_
  intro h
  refine Finset.mem_image.mpr ⟨greedy L ∩ A,Finset.mem_powerset.mpr Finset.inter_subset_left,?_⟩
  ext x
  rw [recover,Finset.mem_inter,hull_iff p,h.recovers (subset L) (greedy_span p L)]
  exact ⟨fun k => h.points nz k.1 k.2,fun k => ⟨h.1 k,subset_span k⟩⟩

theorem catalog_count (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (L : List V) :
    (catalog L).card ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (masks p L))

end QIso.BlockScan

