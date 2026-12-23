import Quasigroup.ParaLeviZero

/-! Contract a square through the preserved form, or restrict a cocycle
along an equivariant isomorphism and a homomorphism of source groups. -/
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

variable {H : Type r} [Group H] [DistribMulAction H W]

omit [DistribMulAction G W] in
theorem normalize (φ : G →* H) (E : V ≃+ W)
    (act : ∀ (g : G) (v : V), E (g • v) = φ g • E v) (h : HOneZero G V) (P : Patch H W) :
    ∃ z : W, ∀ g, P.error (φ g) = φ g • z - z := by
  have e : ∀ a b : G, E.symm (P.error (φ (a*b))) =
      E.symm (P.error (φ a)) + a • E.symm (P.error (φ b)) := by
    intro a b
    apply E.injective
    rw [map_mul,P.cocycle,E.apply_symm_apply,map_add,act,E.apply_symm_apply,E.apply_symm_apply]
  obtain ⟨z,d⟩ := h (fromFunction (fun g => E.symm (P.error (φ g))) e)
  refine ⟨E z,fun g => ?_⟩
  have t := d g
  rw [fromFunction_value] at t
  rw [←act,←map_sub,←t,E.apply_symm_apply]

attribute [local instance] contra adjoint
attribute [local instance 2000] adjointSmul
variable [Module (ZMod p) V] [Finite V]

def viaForm (T : Change (MulEquiv.refl G) V (Covector p V)) :
    Change (MulEquiv.refl G) (V ⊗[ZMod p] V) (AddMonoid.End V) := by
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  let id : Change (MulEquiv.refl G) V V := ⟨AddEquiv.refl _,fun _ _ => rfl⟩
  let U := T.tensor p id
  refine ⟨U.e.trans (contraction p V),fun g v => ?_⟩
  rw [AddEquiv.trans_apply,U.law,contract_act,AddEquiv.trans_apply]

end QIso.Parabolic
