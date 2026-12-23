import Quasigroup.FormRecursion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Star.Basic

/-! Rank-one columns relative to a vector with a chosen functional.
The center of the full endomorphism ring consists of scalars. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

structure Axis (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] where
  v : V
  l : Dual K V
  one : l v = 1

theorem functional (K : Type u) [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {x : V} (nx : x ≠ 0) : ∃ f : Dual K V, f x = 1 := by
  obtain ⟨f,hf⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff K x).mp nx)
  exact ⟨(f x)⁻¹ • f,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hf]⟩

theorem send {x : V} (nx : x ≠ 0) (y : V) : ∃ a : End K V, a x = y := by
  obtain ⟨f,t⟩ := functional K nx
  exact ⟨f.smulRight y,by rw [LinearMap.smulRight_apply,t,one_smul]⟩

namespace Axis
variable (D : Axis K V)

theorem exists_axis (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    [Nontrivial V] : Nonempty (Axis K V) := by
  obtain ⟨x,ne⟩ := exists_ne (0 : V)
  obtain ⟨f,t⟩ := functional K ne
  exact ⟨⟨x,f,t⟩⟩

theorem ne : D.v ≠ 0 := by
  intro h
  have e := D.one
  rw [h,map_zero] at e
  exact zero_ne_one e

def col (x : V) : End K V := D.l.smulRight x
def projection : End K V := D.col D.v

theorem col_apply (x y : V) : D.col x y = D.l y • x := rfl
theorem col_v (x : V) : D.col x D.v = x := by rw [D.col_apply,D.one,one_smul]

theorem natural (a : End K V) (x : V) : D.col (a x) = a * D.col x := by
  ext y
  rw [End.mul_apply,col_apply,col_apply,map_smul]

theorem idem : D.projection * D.projection = D.projection := by
  rw [projection,← natural,D.col_v]

theorem nonzero : D.projection ≠ 0 := by
  intro h
  exact D.ne ((D.col_v D.v).symm.trans (LinearMap.congr_fun h _))

theorem central (T : End K V) (h : ∀ a, T*a = a*T) : T = D.l (T D.v) • (1 : End K V) := by
  ext x
  have e := LinearMap.congr_fun (h (D.col x)) D.v
  rw [End.mul_apply,D.col_v,End.mul_apply,col_apply] at e
  exact e

include D in
theorem scalar_inj {x y : K} (e : x • (1 : End K V) = y • (1 : End K V)) : x = y := by
  have a := congrArg D.l (LinearMap.congr_fun e D.v)
  simpa only [LinearMap.smul_apply,End.one_apply,map_smul,D.one,smul_eq_mul,mul_one] using a

end Axis
end QIso.Sesqui
