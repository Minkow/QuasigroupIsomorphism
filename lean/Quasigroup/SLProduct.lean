import Quasigroup.LinearType

/-! Special linear factors may use different fields and ranks.
A slot is tested one factor at a time. In particular the two slots
can belong to different factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest
open Matrix Standard Gluing Gluing.Patch Tensor
attribute [local instance] naturalAction contra Tensor.diagonal
universe i u v w t d
variable {p : ℕ} [Fact p.Prime]

structure Factors (p : ℕ) where
  I : Type i
  K : I → Type u
  N : I → Type v
  [finite : Fintype I]
  [decide : DecidableEq I]
  [field : ∀ j, Field (K j)]
  [finiteField : ∀ j, Finite (K j)]
  [characteristic : ∀ j, CharP (K j) p]
  [size : ∀ j, Fintype (N j)]
  [equality : ∀ j, DecidableEq (N j)]
  big : ∀ j, 9 ≤ Fintype.card (N j)
  rank : ∀ j, ¬ p ∣ Nat.card (N j)

namespace Factors
attribute [instance] finite decide field finiteField characteristic size equality
variable (F : Factors.{i,u,v} p)

abbrev factor (j : F.I) := SpecialLinearGroup (F.N j) (F.K j)
abbrev group := ∀ j, F.factor j
abbrev inject (j : F.I) := MonoidHom.mulSingle F.factor j

def Slot (V : Type w) [AddCommGroup V] [DistribMulAction F.group V] :=
  ∀ j, letI := DistribMulAction.compHom V (F.inject j)
       LinearType p (F.K j) (F.N j) V

variable {F} {V : Type w} [AddCommGroup V] [DistribMulAction F.group V]
    {W : Type t} [AddCommGroup W] [DistribMulAction F.group W]

theorem Slot.vanish (T : F.Slot V) : AllSections p F.group V := by
  intro M _ _ _ _ R
  refine AllSections.product (p := p) (H := F.factor) ?_ R
  intro j
  letI := DistribMulAction.compHom V (F.inject j)
  intro X _ _ _ _ S
  exact LinearType.single (p := p) (V := V) (F.big j) (T j) S

omit [Fact p.Prime] in
theorem Slot.fixed (idle : ∀ (g : F.group) (x : V), g • x = x) : F.Slot V := by
  intro j
  letI := DistribMulAction.compHom V (F.inject j)
  exact .inl (fun g => idle (F.inject j g))

variable [Module (ZMod p) V] [Module (ZMod p) W] [Finite V] [Finite W]

theorem Slot.tensor (T : F.Slot V) (U : F.Slot W) :
    AllSections p F.group (V ⊗[ZMod p] W) := by
  intro M _ _ _ _ R
  refine AllSections.product (p := p) (H := F.factor) ?_ R
  intro j
  letI := DistribMulAction.compHom V (F.inject j)
  letI := DistribMulAction.compHom W (F.inject j)
  intro X _ _ _ _ S
  exact LinearType.tensor (p := p) (V := V) (W := W) (F.big j) (F.rank j) (T j) (U j) S

end Factors
end QIso.BlockTest
