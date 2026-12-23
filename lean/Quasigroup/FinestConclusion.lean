import Quasigroup.FinestStructure
import Quasigroup.FinestApply

/-! Intrinsic large-factor restriction for every faithful prime-field representation subject to the one-constituent hypothesis. The group action need not be completely reducible. -/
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

def result (law : PrimitiveLaw.{u,u,u} p c) (f : Function.Injective (SmallSlot.action G V))
    (cap : finrank (ZMod p) V ≤ d) (budget : needed c d ≤ l^2) :
    QuasiCut G p d l :=
  from_family S.blocks (S.sum_le cap) budget law S.changeGroup S.full
    (S.soluble f) (S.kernel_eq f)

end Series

variable [FiniteDimensional (ZMod p) V]

include law f cap budget in
theorem exact_restriction : Nonempty (QuasiCut G p d l) :=
  ⟨(Series.choose p G V).result law f cap budget⟩

omit [Finite G] in
include f cap in
theorem properties :
    IsPGroup p (core p G) ∧ (core p G).Characteristic ∧
      Separation.ClassLE (core p G) (d-1) ∧
      ∀ r : ℕ, d ≤ 2^r → Separation.derived (core p G) r = ⊥ := by
  let T := Series.choose p G V
  refine ⟨T.core_prime f,core_invariant _ _,?_,fun _ h => T.log_dimension f (cap.trans h)⟩
  haveI := core_invariant p G
  exact bot_unique ((Separation.decrease (core p G)
    (Nat.add_le_add_right (Nat.sub_le_sub_right cap 1) 1)).trans (T.class_dimension f).le)

include law f cap budget in
theorem domain_index : (domain p l G).index ≤ p^((costLog d+(l+6))*d) := by
  let T := (Series.choose p G V).result law f cap budget
  exact T.intrinsic ▸ T.price

end QIso.Finest

