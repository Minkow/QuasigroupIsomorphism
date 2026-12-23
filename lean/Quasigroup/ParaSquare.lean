import Quasigroup.ParaLeg

/-! The square of the whole split space uses four ordinary tensor
statements. No condition on divisibility of the rank is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Parabolic
open Gluing Gluing.Patch BlockTest Tensor
attribute [local instance] Tensor.diagonal
universe u v w r t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type r} [AddCommGroup Y] [DistribMulAction G Y]
    {W : Type t} [AddCommGroup W] [DistribMulAction G W] {p : ℕ} [Fact p.Prime]

variable [Module (ZMod p) V] [Module (ZMod p) X] [Module (ZMod p) Y]

theorem flip (h : HOneZero G (Y ⊗[ZMod p] X)) : HOneZero G (X ⊗[ZMod p] Y) :=
  h.pull (TensorProduct.comm _ _ _).toAddEquiv Tensor.swap_eq

namespace Leg
variable (T : Leg G V X) (U : Leg G V Y)

omit [Module (ZMod p) Y] in
theorem extend_left {B : Type r} [AddCommGroup B] [DistribMulAction G B] [Module (ZMod p) B]
    [Module (ZMod p) W] (U : Leg G V B) (c : T.Covers U)
    (a : HOneZero G (X ⊗[ZMod p] W)) (b : HOneZero G (B ⊗[ZMod p] W)) :
    HOneZero G (V ⊗[ZMod p] W) :=
  combine _ _ (extends_cover T U c) a b

theorem square (c : T.Covers U) (xx : HOneZero G (X ⊗[ZMod p] X))
    (yx : HOneZero G (Y ⊗[ZMod p] X)) (xy : HOneZero G (X ⊗[ZMod p] Y))
    (yy : HOneZero G (Y ⊗[ZMod p] Y)) : HOneZero G (V ⊗[ZMod p] V) :=
  T.extend_left U c (flip (T.extend_left U c xx yx)) (flip (T.extend_left U c xy yy))

end Leg

end QIso.Parabolic
