import Quasigroup.BlockScanRoutes

/-! An executable permuted direct decomposition. Entries and inverse entries use only the orbit representatives, the given action and prime-field sums. -/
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

variable (m : x ∈ L.toFinset) (T : List G)
    (hits : ∀ i : Label L, route T x i • x ∈ i.val)

def chartAt : V ≃ₗ[ZMod p] (Label L → space p (tag m)) :=
  F.chart.trans (LinearEquiv.piCongrRight fun i =>
    (F.shift (route T x i) (tag m) i (F.routed m T hits i)).symm)

theorem forward (v : V) (i : Label L) :
    (F.chartAt m T hits v i).val = (route T x i)⁻¹ • component i v := rfl

theorem backward (t : Label L → space p (tag m)) :
    (F.chartAt m T hits).symm t = ∑ i, route T x i • (t i).val := rfl

theorem support (v : V) (i : Label L) :
    (∀ j, j ≠ i → F.chartAt m T hits v j = 0) ↔ v ∈ block p i := by
  have h (j : Label L) : F.chartAt m T hits v j = 0 ↔ F.chart v j = 0 :=
    (F.shift (route T x j) (tag m) j (F.routed m T hits j)).symm.map_eq_zero_iff
  simp only [h,F.supported]

theorem permuted : CyclicScan.Permutes (F.chartAt m T hits) (⊤ : Subgroup G) := by
  intro g _
  refine ⟨F.perm g,fun v i k => (F.support m T hits _ _).mpr ?_⟩
  exact F.carried g i ((F.support m T hits v i).mp k)

def layout : Finest.Layout p G V where
  I := Label L
  inh := ⟨tag m⟩
  U := space p (tag m)
  pos := by rw [space_eq]; exact F.nonzero _
  coord := F.chartAt m T hits
  maps := F.permuted m T hits

theorem layout_width : (F.layout m T hits).width = (parts L).card :=
  Fintype.card_coe _

end Frame

end QIso.BlockScan

