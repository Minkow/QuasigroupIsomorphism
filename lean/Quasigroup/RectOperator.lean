import Quasigroup.FilterTransfer
import Mathlib.LinearAlgebra.Prod

/-! Precomposition reverses products, which makes no difference
for polynomials in a single operator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {W : Type w} [AddCommGroup W] [Module K W] {a : Shape}
  {A : End K V} {B : End K W}

def post (V : Type v) [AddCommGroup V] [Module K V] (B : End K W) :
    AddMonoid.End (V →ₗ[K] W) :=
  AddMonoidHom.mk' (fun X => B.comp X) fun _ _ => LinearMap.comp_add _ _ _

def pre (W : Type w) [AddCommGroup W] [Module K W] (A : End K V) :
    AddMonoid.End (V →ₗ[K] W) :=
  AddMonoidHom.mk' (fun X => X.comp A) fun _ _ => LinearMap.add_comp _ _ _

theorem post_ann (V : Type v) [AddCommGroup V] [Module K V]
    (h : a.forward B = 0) : a.forward (post V B) = 0 := by
  apply DFunLike.ext
  intro X
  let l : AddMonoid.End (V →ₗ[K] W) →+ (V →ₗ[K] W) := AddMonoidHom.eval X
  let r : End K W →+ (V →ₗ[K] W) :=
    AddMonoidHom.mk' (fun C => C.comp X) (fun _ _ => LinearMap.add_comp _ _ _)
  have same (n : ℕ) : l (post V B ^ n) = r (B^n) := by
    change (post V B ^ n) X = (B^n).comp X
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change B.comp ((post V B ^ n) X) = _
      rw [ih]
      rfl
  have e := a.forward_equal _ _ same
  rw [h,map_zero] at e
  exact e

theorem pre_ann (W : Type w) [AddCommGroup W] [Module K W]
    (h : a.forward A = 0) : a.forward (pre W A) = 0 := by
  apply DFunLike.ext
  intro X
  let l : AddMonoid.End (V →ₗ[K] W) →+ (V →ₗ[K] W) := AddMonoidHom.eval X
  let r : End K V →+ (V →ₗ[K] W) :=
    AddMonoidHom.mk' (fun C => X.comp C) (fun _ _ => LinearMap.comp_add _ _ _)
  have same (n : ℕ) : l (pre W A ^ n) = r (A^n) := by
    change (pre W A ^ n) X = X.comp (A^n)
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ]
      change ((pre W A ^ n) X).comp A = _
      rw [ih]
      rfl
  have e := a.forward_equal _ _ same
  rw [h,map_zero] at e
  exact e

end QIso.BlockTest
