import Quasigroup.AxisFrameNest

/-! A coordinate injection with extension by zero and restriction yields a split frame. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisFrame
open Matrix Glue.Frame Module
universe u v w t s
variable {K : Type v} [Field K] {I : Type w}
    {N : Type t} {J : Type s}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000

open Function
variable (K) (e : I ↪ N)

def fill : (I → K) →ₗ[K] (N → K) where
  toFun x := Function.extend e x 0
  map_add' x y := by
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      simp only [Pi.add_apply,e.injective.extend_apply]
    simp only [Pi.add_apply,Function.extend_apply' _ _ _ h,Pi.zero_apply,add_zero]
  map_smul' a x := by
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      simp only [RingHom.id_apply,Pi.smul_apply,e.injective.extend_apply]
    simp only [RingHom.id_apply,Pi.smul_apply,Function.extend_apply' _ _ _ h,Pi.zero_apply,smul_zero]

def coord : Split K I N where
  pair := (fill K e,LinearMap.funLeft K K e)
  valid := by
    apply LinearMap.ext
    intro x
    funext i
    exact e.injective.extend_apply x 0 i

variable {K e}
theorem at_coord (x : I → K) (i : I) : (coord K e).left x (e i) = x i :=
  e.injective.extend_apply x 0 i

theorem outside {j : N} (x : I → K) (h : j ∉ Set.range e) : (coord K e).left x j = 0 :=
  Function.extend_apply' _ _ _ h

theorem project (x : N → K) (i : I) : (coord K e).right x i = x (e i) := rfl

end QIso.AxisFrame

