import Quasigroup.SLSplit

/-! Vanishing of first cohomology on every mixed subquotient,
in both orders, over an arbitrary finite field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest.Standard
open Matrix Gluing Gluing.Patch
attribute [local instance] action naturalAction contra Tensor.diagonal
universe u v w
variable (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Finite K] [CharP K p]
    {N : Type v} [Fintype N] [DecidableEq N] (rank : 9 ≤ Fintype.card N)

variable [vec : Module (ZMod p) K]
attribute [local instance] adjoint
attribute [local instance 2000] adjointSmul

include rank vec

theorem sl_end :
    HOneZero (SpecialLinearGroup N K) (AddMonoid.End (N → K)) := by
  letI : FiniteDimensional (ZMod p) (N → K) := Module.Finite.of_finite
  apply (sl_mixed p K rank).pull (contraction p (N → K)).symm
  intro g f
  apply (contraction p (N → K)).injective
  rw [contract_act,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

variable (invertible : ¬ p ∣ Nat.card N)
include invertible

theorem sl_end_sections :
    AllSections p (SpecialLinearGroup N K) (AddMonoid.End (N → K)) :=
  (Coefficient.conjugation_split p K (by omega : 5 ≤ Fintype.card N) invertible).sections (p := p)
    (sl_end p K rank)

theorem sl_mixed_sections :
    AllSections p (SpecialLinearGroup N K) (Covector p (N → K) ⊗[ZMod p] (N → K)) := by
  letI : FiniteDimensional (ZMod p) (N → K) := Module.Finite.of_finite
  let e := contraction p (N → K)
  have h (g : SpecialLinearGroup N K) (f : AddMonoid.End (N → K)) :
      e.symm (g • f) = g • e.symm f := by
    apply e.injective
    unfold e
    rw [contract_act,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  intro M _ _ _ _ R
  exact sl_end_sections p K rank invertible
    ((Tensor.Section.graphOf e.symm.toAddMonoidHom e.symm.surjective h).trans R)

theorem sl_reverse_sections :
    AllSections p (SpecialLinearGroup N K) ((N → K) ⊗[ZMod p] Covector p (N → K)) := by
  intro M _ _ _ _ R
  exact sl_mixed_sections p K rank invertible (Tensor.exchange.trans R)

end QIso.BlockTest.Standard
