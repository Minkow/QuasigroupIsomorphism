import Quasigroup.SignedStackIndex
import Quasigroup.SignedJointSquare
import Quasigroup.SignedProjection

/-! Simultaneous actions on separate slots have an exact product
criterion in the doubled congruence problem. -/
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

open Module Congruence
variable [DistribMulAction A X] [DistribMulAction B Y]
  [Module (ZMod p) X] [Module (ZMod p) Y]
  {δ : Type*} {ε : Type*}
  {D : Static (ZMod p) X δ} {E : Static (ZMod p) Y ε}

structure Separate (f : A →* G) (k : B →* G) (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction A X] [DistribMulAction G X]
    [DistribMulAction B Y] [DistribMulAction G Y] : Prop where
  joint : Joint f k
  left : Agrees f X
  right : Agrees k Y
  idle : ∀ a : A, ∀ y : Y, f a • y = y
  fixed : ∀ b : B, ∀ x : X, k b • x = x

namespace Separate
variable (h : Separate f k X Y)
include h

omit [Module (ZMod p) X] [Module (ZMod p) Y] in
theorem value (a : A) (b : B) (z : X × Y) :
    (f a * k b) • z = (a • z.1,b • z.2) := by
  rw [mul_smul]
  exact Prod.ext (show f a • (k b • z.1) = _ by rw [h.fixed,h.left])
    (show f a • (k b • z.2) = _ by rw [h.idle,h.right])

theorem ambient (d : ∀ a : A, action p A X a ∈ D.group)
    (e : ∀ b : B, action p B Y b ∈ E.group) (g : G) :
    action p G (X × Y) g ∈ (stack D E).group := by
  obtain ⟨a,b,rfl⟩ := h.joint.onto g
  exact stacked D E (d a) (e b) (h.value a b)

theorem lift (g : Stacked D E) (a : Stacked.firstHom D E g ∈ (action p A X).range)
    (b : Stacked.secondHom D E g ∈ (action p B Y).range) :
    g.val ∈ (action p G (X × Y)).range := by
  obtain ⟨x,u⟩ := a
  obtain ⟨y,v⟩ := b
  exact ⟨f x*k y,Units.ext (LinearMap.ext fun z =>
    (h.value x y z).trans (g.components u.symm v.symm z).symm)⟩

theorem index [Finite X] [Finite Y] :
    (action p G (X × Y)).range.relIndex (stack D E).group ≤
      (action p A X).range.relIndex D.group * (action p B Y).range.relIndex E.group := by
  letI : FiniteDimensional (ZMod p) X := Module.Finite.of_finite
  letI : FiniteDimensional (ZMod p) Y := Module.Finite.of_finite
  letI := Congruence.Frame.finite (k := ZMod p) (V := X)
  letI := Congruence.Frame.finite (k := ZMod p) (V := Y)
  exact Stacked.index _ _ _ h.lift

end Separate

end QIso.Signed
