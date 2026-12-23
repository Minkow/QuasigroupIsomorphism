import Quasigroup.ScalarInvolution

/-! A normalized matrix coefficient for an arbitrary anti-involution.
The two axes need not coincide. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

variable [StarRing (End K V)]

structure Axes (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    [StarRing (End K V)] where
  A : Axis K V
  D : Axis K V
  fixed : star A.projection D.v = D.v

namespace Axes

theorem from_axis (A : Axis K V) : Nonempty (Axes K V) := by
  have ne : star A.projection ≠ 0 := by
    intro h
    exact A.nonzero (by rw [← star_star A.projection,h,star_zero])
  obtain ⟨x,hx⟩ := not_forall.mp (mt LinearMap.ext_iff.mpr ne)
  change star A.projection x ≠ 0 at hx
  obtain ⟨l,hl⟩ := functional K hx
  refine ⟨⟨A,⟨_,l,hl⟩,?_⟩⟩
  change star A.projection (star A.projection x) = star A.projection x
  rw [← End.mul_apply,← star_mul,A.idem]

theorem exists_axes (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    [StarRing (End K V)] [Nontrivial V] : Nonempty (Axes K V) :=
  from_axis (Classical.choice (Axis.exists_axis K V))

variable (P : Axes K V)
def coefficient (x y : V) := P.D.l (star (P.A.col x) y)

theorem normalize : P.coefficient P.A.v P.D.v = 1 := (congrArg P.D.l P.fixed).trans P.D.one

theorem balance (a : End K V) (x y : V) :
    P.coefficient (a x) y = P.coefficient x (star a y) := by
  rw [coefficient,Axis.natural,star_mul,End.mul_apply]
  rfl

theorem reverse_balance (a : End K V) (x y : V) :
    P.coefficient x (a y) = P.coefficient (star a x) y := by
  rw [P.balance,star_star]

theorem left (c : K) (x y : V) :
    P.coefficient (c • x) y = P.A.fieldMap c * P.coefficient x y := by
  have t : P.A.col (c • x) = c • P.A.col x := by
    ext a
    rw [Axis.col_apply,LinearMap.smul_apply,Axis.col_apply,smul_comm]
  rw [coefficient,t,P.A.scaled,LinearMap.smul_apply,map_smul]
  rfl

theorem right (c : K) (x y : V) :
    P.coefficient x (c • y) = c * P.coefficient x y := by
  rw [coefficient,map_smul,map_smul]
  rfl

theorem regular (x : V) (h : ∀ y, P.coefficient x y = 0) : x = 0 := by
  by_contra ne
  obtain ⟨a,ha⟩ := send (K := K) ne P.A.v
  have t := P.normalize
  rw [← ha,P.balance,h] at t
  exact zero_ne_one t

end Axes
end QIso.Sesqui
