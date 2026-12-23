import Quasigroup.SLCoboundaries

/-! Combine coboundary results using two equivariant summands of the
identity. No splitting of an arbitrary invariant subspace is involved. -/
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

structure Leg (G V X : Type*) [Group G] [AddCommGroup V] [AddCommGroup X]
    [DistribMulAction G V] [DistribMulAction G X] where
  out : V →+ X
  back : X →+ V
  go : ∀ (g : G) x, out (g • x) = g • out x
  ret : ∀ (g : G) x, back (g • x) = g • back x

namespace Leg
variable (T : Leg G V X) (U : Leg G V Y)

def Covers : Prop := ∀ v, T.back (T.out v) + U.back (U.out v) = v

theorem one (P : Patch G V) (h : HOneZero G X) :
    ∃ z, ∀ g, T.back (T.out (P.error g)) = g • z - z := by
  obtain ⟨z,e⟩ := h (P.compose T.out T.go)
  refine ⟨T.back z,fun g => ?_⟩
  rw [←P.compose_error T.out T.go,e,map_sub,T.ret]

theorem combine (c : T.Covers U) (x : HOneZero G X) (y : HOneZero G Y) : HOneZero G V := by
  intro P
  obtain ⟨a,e⟩ := T.one P x
  obtain ⟨b,d⟩ := U.one P y
  refine ⟨a+b,fun g => ?_⟩
  rw [←c (P.error g),e,d,smul_add]
  abel

variable [Module (ZMod p) V] [Module (ZMod p) X] [Module (ZMod p) Y] [Module (ZMod p) W]

def extend (W : Type t) [AddCommGroup W] [DistribMulAction G W] [Module (ZMod p) W] :
    Leg G (V ⊗[ZMod p] W) (X ⊗[ZMod p] W) where
  out := ((T.out.toZModLinearMap p).rTensor W).toAddMonoidHom
  back := ((T.back.toZModLinearMap p).rTensor W).toAddMonoidHom
  go := Tensor.intertwines _ T.go
  ret := Tensor.intertwines _ T.ret

theorem extends_cover (c : T.Covers U) : (T.extend (p := p) W).Covers (U.extend W) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero,zero_add]
  | add a b e f =>
    rw [map_add,map_add,map_add,map_add,add_add_add_comm,e,f]
  | tmul x y =>
    simp only [extend,LinearMap.toAddMonoidHom_coe,LinearMap.rTensor_tmul]
    change T.back (T.out x) ⊗ₜ[ZMod p] y + U.back (U.out x) ⊗ₜ[ZMod p] y = _
    rw [←TensorProduct.add_tmul,c]
end Leg

end QIso.Parabolic
