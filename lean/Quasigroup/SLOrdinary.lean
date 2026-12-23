import Quasigroup.SLEndomorphisms
import Quasigroup.SameOrientation

/-! The ordinary tensor lemma for the special linear group.
For the two equal orientations the proof covers subquotients.
For the mixed orientations the tensor is taken in full. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Standard
open Matrix
universe u v
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Finite K] [CharP K p]
  {I : Type v} [Fintype I] {d : I → Shape} {i j : I}
attribute [local instance] action

open Gluing Gluing.Patch
attribute [local instance] contra Tensor.diagonal adjoint
attribute [local instance 2000] adjointSmul
open scoped TensorProduct
variable (large : 3 ≤ Fintype.card I)

variable (p K d)

abbrev NatSpace (K : Type u) (d : I → Shape) := Space K (letters d)
abbrev CoSpace (p : ℕ) (K : Type u) [Field K] (d : I → Shape) :=
  Covector p (NatSpace K d)
abbrev Special (K : Type u) [Field K] (d : I → Shape) := GroupOf K (letters d)

section Subquotient
variable {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Finite M]
    [DistribMulAction (Special K d) M]
include large

include p in
theorem natural (D : Tensor.Section (Special K d) (NatSpace K d) M) :
    HOneZero (Special K d) M :=
  fun P => (family p K d).no_quotient (roots p K (letters d) (other large)) P D
    (fun i j _ => (family p K d).nat_drop i j)

theorem dual (D : Tensor.Section (Special K d) (CoSpace p K d) M) :
    HOneZero (Special K d) M :=
  fun P => (family p K d).no_quotient (roots p K (letters d) (other large)) P D
    (fun i j _ => (family p K d).dual_drop i j)

theorem co_same (D : Tensor.Section (Special K d) (CoSpace p K d ⊗[ZMod p] CoSpace p K d) M) :
    HOneZero (Special K d) M :=
  let R := roots p K (letters d) (other large)
  fun P => (family p K d).no_quotient R P D ((family p K d).cotensor_drop R)

variable [Module (ZMod p) K]

theorem same (D : Tensor.Section (Special K d) (NatSpace K d ⊗[ZMod p] NatSpace K d) M) :
    HOneZero (Special K d) M :=
  let R := roots p K (letters d) (other large)
  fun P => (family p K d).no_quotient R P D ((family p K d).tensor_drop R)

end Subquotient

variable [Module (ZMod p) K]
include large

theorem mixed : HOneZero (Special K d) (CoSpace p K d ⊗[ZMod p] NatSpace K d) := by
  letI : FiniteDimensional (ZMod p) (NatSpace K d) := Module.Finite.of_finite
  exact (endomorphisms p K d large).pull (contraction p (NatSpace K d)) contract_act

theorem reversed : HOneZero (Special K d) (NatSpace K d ⊗[ZMod p] CoSpace p K d) := by
  exact (mixed p K d large).pull (TensorProduct.comm (ZMod p) _ _).toAddEquiv Tensor.swap_eq

end QIso.BlockTest.Standard
