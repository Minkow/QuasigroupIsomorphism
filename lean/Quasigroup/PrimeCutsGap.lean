import Quasigroup.FinestWide

/-! An abelian excess is preserved by inverse images and by arbitrary intersections. No normality in the ambient group is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

abbrev PrimitiveInput (c : ℕ) := ∀ p : ℕ, ∀ [Fact p.Prime],
  NaturalAction.PrimitiveLaw.{u,u,u} p c

structure Gap (R H : Subgroup G) : Prop where
  lower : R ≤ H
  upper : ⁅H,H⁆ ≤ R

namespace Gap
variable {R H : Subgroup G} {W : Type v} [Group W]

theorem preimage (g : Gap R H) (φ : W →* G) : Gap (R.comap φ) (H.comap φ) where
  lower := Subgroup.comap_mono g.lower
  upper := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    rw [mem_comap,map_commutatorElement]
    exact g.upper (Subgroup.commutator_mem_commutator (mem_comap.mp hx) (mem_comap.mp hy))

theorem meet {I : Type v} {S T : I → Subgroup G} (g : ∀ i, Gap (S i) (T i)) :
    Gap (⨅ i, S i) (⨅ i, T i) where
  lower := iInf_mono fun i => (g i).lower
  upper := le_iInf fun i => (Subgroup.commutator_mono (iInf_le _ i) (iInf_le _ i)).trans
    (g i).upper

end Gap

end QIso.PrimeCuts

