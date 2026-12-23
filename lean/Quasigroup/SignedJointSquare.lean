import Quasigroup.SignedTwice
import Quasigroup.SignedCommuting

/-! On a mixed summand one factor has no invariants. On an unmixed
summand the other factor is perfect and acts trivially. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Gluing Gluing.Patch Tensor Parabolic Ordinary Separation
attribute [local instance] Tensor.diagonal
universe u v w t l r m
variable {A : Type u} [Group A] {B : Type v} [Group B] {G : Type w} [Group G]
  {X : Type t} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type l} [AddCommGroup Y] [DistribMulAction G Y]
  {p : ℕ} [Fact p.Prime]
  {f : A →* G} {k : B →* G}

variable [Module (ZMod p) X] [Module (ZMod p) Y]
  [DistribMulAction A X]

theorem Agrees.tensor [DistribMulAction A Y] (a : Agrees f X) (b : Agrees f Y) :
    Agrees f (X ⊗[ZMod p] Y) := by
  intro g z
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero,smul_zero]
  | add x y hx hy => rw [smul_add,smul_add,hx,hy]
  | tmul x y => rw [Tensor.pure,Tensor.pure,a,b]

omit [DistribMulAction A X] in
theorem idle_tensor (fix : ∀ a : A, ∀ x : X, f a • x = x)
    (fixed : ∀ a : A, ∀ y : Y, f a • y = y) :
    ∀ a : A, ∀ z : X ⊗[ZMod p] Y, f a • z = z := by
  intro g z
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero]
  | add x y hx hy => rw [smul_add,hx,hy]
  | tmul x y => rw [Tensor.pure,fix,fixed]

theorem Joint.cross (h : Joint f k) (a : Active A X) (e : Agrees f X)
    [Finite Y] (fix : ∀ a : A, ∀ y : Y, f a • y = y) :
    HOneZero G (X ⊗[ZMod p] Y) := by
  letI := DistribMulAction.compHom Y f
  have u : Agrees f Y := fun _ _ => rfl
  exact h.active (e.tensor u) (a.rows (p := p) fix).exchange

theorem Joint.square [DistribMulAction B Y] [Finite Y] (h : Joint f k)
    (a : Vanishing p A X) (b : Vanishing p B Y) (e : Agrees f X) (t : Agrees k Y)
    (fix : ∀ a : A, ∀ y : Y, f a • y = y)
    (fixed : ∀ b : B, ∀ x : X, k b • x = x) :
    HOneZero G ((X × Y) ⊗[ZMod p] (X × Y)) := by
  have mixed := h.cross (p := p) a.active e fix
  exact Leg.square _ _ leg_pair
    (h.fixed (e.tensor e) a.square b.perfect (idle_tensor fixed fixed))
    (Parabolic.flip mixed) mixed
    (h.swap.fixed (t.tensor t) b.square a.perfect (idle_tensor fix fix))

end QIso.Signed
