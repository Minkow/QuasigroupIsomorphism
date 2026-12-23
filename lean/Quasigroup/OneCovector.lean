import Quasigroup.LinearSupport

/-! A single prime-field covector per extension-field functional
suffices inside the group of linear transformations over that
extension. Multiplying the input by a field scalar recovers all
components. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Module LinearMap
open Matrix (SpecialLinearGroup)
universe u v w t
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N]
    {P : Subgroup (SpecialLinearGroup N K)}

open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
variable {p : ℕ} [Fact p.Prime]

variable {V : Type w} [AddCommGroup V] [Module K V] {ψ : K →+ ZMod p}

def encode (ψ : K →+ ZMod p) (f : V →ₗ[K] K) : Covector p V :=
  ψ.comp f.toAddMonoidHom

theorem encode_inj (one : ψ 1 = 1) : Function.Injective (encode (V := V) ψ) := by
  intro f g e
  apply LinearMap.ext
  intro x
  by_contra ne
  let a := (f x - g x)⁻¹
  have h : ψ (f (a • x)) = ψ (g (a • x)) := DFunLike.congr_fun e _
  rw [←sub_eq_zero,←map_sub,map_smul,map_smul,←smul_sub,smul_eq_mul,inv_mul_cancel₀
    (sub_ne_zero.mpr ne),one] at h
  exact one_ne_zero h

theorem encode_fixed (one : ψ 1 = 1) (f : V →ₗ[K] K) (T : V →ₗ[K] V) :
    (∀ x, encode ψ f (T x) = encode ψ f x) ↔ ∀ x, f (T x) = f x := by
  constructor
  · intro h
    have e : f.comp T = f := encode_inj one (DFunLike.ext _ _ h)
    exact fun x => LinearMap.congr_fun e x
  exact fun h x => congrArg ψ (h x)

theorem sl_encode_fixed (one : ψ 1 = 1) (f : (N → K) →ₗ[K] K) (g : SpecialLinearGroup N K) :
    g • encode ψ f = encode ψ f ↔ ∀ x, f (g.val *ᵥ x) = f x := by
  refine Iff.trans ?_ (encode_fixed one f (Matrix.toLin' g.val))
  constructor
  · intro e x
    have h := DFunLike.congr_fun e (g • x)
    rw [contra_apply,inv_smul_smul] at h
    exact h.symm
  intro h
  apply DFunLike.ext
  intro x
  rw [contra_apply]
  have t : encode ψ f (g • g⁻¹ • x) = encode ψ f (g⁻¹ • x) := h _
  rw [smul_inv_smul] at t
  exact t.symm

end QIso.SmallIndex
