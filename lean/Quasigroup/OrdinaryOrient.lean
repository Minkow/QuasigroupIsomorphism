import Quasigroup.OrdinaryLinear

/-! Ordinary tensors on a group in special linear coordinates. Allow an
arbitrary relabeling of the group, the module, or both. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Ordinary
open Gluing Gluing.Patch BlockTest Tensor Separation
attribute [local instance] contra Tensor.diagonal
universe u v w t r i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

open Matrix Standard
attribute [local instance] naturalAction
variable {K : Type t} [Field K] {N : Type r} [DecidableEq N] [Fintype N]
    (large : 9 ≤ Fintype.card N)

variable [Finite K] [CharP K p] {σ : SpecialLinearGroup N K ≃* G}

def Slot (p : ℕ) (σ : SpecialLinearGroup N K ≃* G)
    (X : Type*) [AddCommGroup X] [DistribMulAction G X] :=
  Nonempty (Change σ X (N → K)) ∨
  Nonempty (Change σ X (Covector p (N → K)))

include large

theorem Slot.single (A : Slot p σ X) : Active G X := by
  rcases A with a|a
  · exact (vector p K large).transfer (Classical.choice a)
  exact (functional p K large).transfer (Classical.choice a)

attribute [local instance] Tensor.diagonal
variable [Module (ZMod p) X] [Module (ZMod p) Y]

theorem Slot.tensor (A : Slot p σ X) (B : Slot p σ Y) :
    HOneZero G (X ⊗[ZMod p] Y) := by
  letI := primeSpace p K K
  letI : Finite (Covector p (N → K)) :=
    Finite.of_injective (fun f => (f : (N → K) → ZMod p))
      (fun _ _ h => DFunLike.ext _ _ (congrFun h))
  letI : FiniteDimensional (ZMod p) (N → K) := Module.Finite.of_finite
  letI : FiniteDimensional (ZMod p) (Covector p (N → K)) := Module.Finite.of_finite
  letI : Finite ((N → K) ⊗[ZMod p] (N → K)) := Module.finite_of_finite (ZMod p)
  letI : Finite (Covector p (N → K) ⊗[ZMod p] Covector p (N → K)) :=
    Module.finite_of_finite (ZMod p)
  rcases A with a|a <;> rcases B with b|b
  · exact ((Classical.choice a).tensor p (Classical.choice b)).pull (sl_natural_tensor p K large (Section.same _ _))
  · exact ((Classical.choice a).tensor p (Classical.choice b)).pull (sl_reverse p K large)
  · exact ((Classical.choice a).tensor p (Classical.choice b)).pull (sl_mixed p K large)
  exact ((Classical.choice a).tensor p (Classical.choice b)).pull (sl_dual_tensor p K large (Section.same _ _))

end QIso.Ordinary
