import Quasigroup.FinestExistence
import Quasigroup.FinestImage
import Quasigroup.CutIntrinsic

/-! For every faithful modular action the only structural input here is the one-block law. No flag, primitive decomposition, or separate hypothesis on a joint kernel is supplied. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing Tensor.Problem.NaturalAction
variable (S : Series p G V)
variable [Finite G] {c d l : ℕ} (law : PrimitiveLaw.{u,u,u} p c)
  (f : Function.Injective (SmallSlot.action G V))
  (cap : finrank (ZMod p) V ≤ d) (budget : needed c d ≤ l^2)

namespace Series

include cap in
theorem sum_le : ∑ i, (S.blocks.Q i).a ≤ d :=
  S.total.le.trans cap

include f cap budget law in
theorem one_prime : ∃ J : Finset (Labels S.piece),
    (∀ j ∈ J, Live (S.blocks.Q j) (p^(l^2))) ∧
    ∃ T : Cut.Section G (∀ j : J, retained (S.blocks.Q j.val) (p^(l^2))),
      T.domain.index ≤ p^((costLog d+(l+6))*d) :=
  S.blocks.untrimmed (S.sum_le cap) budget law S.changeGroup S.full (S.soluble f)

end Series

variable [FiniteDimensional (ZMod p) V]

include law f cap budget in
theorem restriction : ∃ (I : Type u) (_ : Fintype I) (Q : I → Problem.{u,u,u} p),
    (∑ i, (Q i).a = finrank (ZMod p) V) ∧
    ∃ J : Finset I, (∀ j ∈ J, Live (Q j) (p^(l^2))) ∧
      ∃ T : Cut.Section G (∀ j : J, retained (Q j.val) (p^(l^2))),
        T.domain.index ≤ p^((costLog d+(l+6))*d) := by
  let T := Series.choose p G V
  exact ⟨_,inferInstance,T.blocks.Q,T.total,T.one_prime law f cap budget⟩

end QIso.Finest

