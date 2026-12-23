import Quasigroup.DetectionSpanning
import Quasigroup.TensorAction

/-! Tensoring additive endomorphisms is biadditive over a prime field.
All calculations can be reduced to their values on pure tensors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
attribute [local instance] Tensor.diagonal

theorem by_pure {f g : End (X ⊗[ZMod p] Y)}
    (h : ∀ x y, f (x ⊗ₜ[ZMod p] y) = g (x ⊗ₜ[ZMod p] y)) : f = g := by
  apply AddMonoidHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x y => exact h x y

def box (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y] :
    End X →+ End Y →+ End (X ⊗[ZMod p] Y) :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun g =>
    (TensorProduct.map (f.toZModLinearMap p) (g.toZModLinearMap p)).toAddMonoidHom) (by
      intro a b
      apply by_pure
      intro x y
      change f x ⊗ₜ[ZMod p] (a y + b y) = (f x ⊗ₜ[ZMod p] a y) + (f x ⊗ₜ[ZMod p] b y)
      exact TensorProduct.tmul_add _ _ _)) (by
    intro a b
    apply AddMonoidHom.ext
    intro g
    apply by_pure
    intro x y
    change (a x + b x) ⊗ₜ[ZMod p] g y = (a x ⊗ₜ[ZMod p] g y) + (b x ⊗ₜ[ZMod p] g y)
    exact TensorProduct.add_tmul _ _ _)

theorem box_eval (f : End X) (g : End Y) (x : X) (y : Y) :
    box p f g (x ⊗ₜ[ZMod p] y) = f x ⊗ₜ[ZMod p] g y := rfl

end QIso.Detection
