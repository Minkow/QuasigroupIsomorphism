import Quasigroup.DetectionBox

/-! A pair of endomorphisms records the two slot actions. The symmetric
cross term includes both orders and can be computed before any quotient. -/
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


def acts (X : Type*) [AddCommGroup X] [DistribMulAction G X] : G →* End X where
  toFun := DistribMulAction.toAddMonoidHom X
  map_one' := AddMonoidHom.ext fun x => one_smul G x
  map_mul' a b := AddMonoidHom.ext fun x => mul_smul a b x

def both (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction G X] [DistribMulAction G Y] : G →* (End X × End Y) :=
  (acts X).prod (acts Y)

def cross (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y] :
    (End X × End Y) →+ (End X × End Y) →+ End (X ⊗[ZMod p] Y) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b =>
    box p a.1 b.2 + box p b.1 a.2) (by
      intro t u
      dsimp only [Prod.fst_add,Prod.snd_add]
      rw [map_add,map_add,AddMonoidHom.add_apply,add_add_add_comm])) (by
    intro s t
    apply AddMonoidHom.ext
    intro u
    change box p (s.1 + t.1) u.2 + box p u.1 (s.2 + t.2) = _
    rw [map_add,map_add,AddMonoidHom.add_apply,add_add_add_comm]
    rfl)

theorem cross_eval (a b : End X × End Y) (x : X) (y : Y) :
    cross p a b (x ⊗ₜ[ZMod p] y) =
      (a.1 x ⊗ₜ[ZMod p] b.2 y) + (b.1 x ⊗ₜ[ZMod p] a.2 y) := rfl

theorem cross_pre (a b : End X × End Y) (g : G) :
    cross p a b * acts (X ⊗[ZMod p] Y) g =
      cross p (a * both X Y g) (b * both X Y g) := by
  apply by_pure
  intro x y
  change cross p a b (g • (x ⊗ₜ[ZMod p] y)) = _
  rw [Tensor.pure]
  rfl

theorem prod_apply (a b : End X) (x : X) : (a*b) x = a (b x) := rfl

theorem cross_mul (a b c d : End X × End Y) :
    cross p a b * cross p c d =
      cross p (a*c) (b*d) + cross p (a*d) (b*c) := by
  apply by_pure
  intro x y
  change cross p a b (cross p c d (x ⊗ₜ[ZMod p] y)) = _
  rw [cross_eval c d,map_add,cross_eval,cross_eval,AddMonoidHom.add_apply,
    cross_eval,cross_eval]
  simp only [Prod.fst_mul,Prod.snd_mul,prod_apply]
  abel

end QIso.Detection
