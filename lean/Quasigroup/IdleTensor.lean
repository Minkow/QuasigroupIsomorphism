import Quasigroup.SectionSums
import Quasigroup.TrivialTensor

/-! If one slot is fixed, the tensor is a finite family of copies
of the other slot. This suffices even when the subquotient mixes
the different copies. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest
open Gluing Gluing.Patch Tensor
universe u v w d
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

attribute [local instance] diagonal
namespace AllSections
variable [Module (ZMod p) V] [Module (ZMod p) W]

theorem flip (h : AllSections.{u,max v w,d} p G (V ⊗[ZMod p] W)) :
    AllSections.{u,max v w,d} p G (W ⊗[ZMod p] V) := by
  intro M _ _ _ _ R
  exact h (exchange.trans R)

theorem idle [Finite V] (fix : ∀ (g : G) (v : V), g • v = v)
    (h : AllSections.{u,w,d} p G W) : AllSections.{u,max v w,d} p G (V ⊗[ZMod p] W) := by
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  let I := Fin (Module.finrank (ZMod p) V)
  have H : AllSections.{u,w,d} p G (I → W) := by
    intro M _ _ _ _ R
    exact family (p := p) (A := fun _ : I => W) (fun _ => h) R
  intro M _ _ _ _ R
  exact of_equiv (p := p) H (rows p V W).toAddEquiv (fun g v => funext (row_acts fix g v)) R

theorem idle_right [Finite W] (fix : ∀ (g : G) (w : W), g • w = w)
    (h : AllSections.{u,v,d} p G V) : AllSections.{u,max v w,d} p G (V ⊗[ZMod p] W) := by
  intro M _ _ _ _ R
  exact idle (p := p) fix h (exchange.trans R)

end AllSections
end QIso.BlockTest
