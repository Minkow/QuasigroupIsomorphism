import Supplement.Recognition.DerivedRoot

/-!
# Translations at a singular point

A translation with parameter w acts by a shear on the perpendicular
space. The last scalar records the action in the remaining direction.
We work with ambient linear equivalences so that subgroup calculations
also apply to the derived group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}

abbrev twist (O : Model K V) := O.s.σ O.s.η

theorem cancel (O : Model K V) : twist O * O.s.η = 1 := (mul_comm _ _).trans O.s.norm

def Slide (O : Model K V) (x w : V) (t : K) (g : V ≃ₗ[K] V) :=
  ∀ v, g v = v + step O x w v + (t * O.B x v) • x

def Long (O : Model K V) (x : V) (t : K) (g : V ≃ₗ[K] V) :=
  ∀ v, g v = v + (t * O.B x v) • x

def Short (O : Model K V) (x w : V) (g : V ≃ₗ[K] V) :=
  ∀ v, g v = v + step O x w v

theorem Short.slide (a : Short O x w g) : Slide O x w 0 g := by
  intro v
  rw [a,zero_mul,zero_smul,add_zero]

theorem Slide.short (a : Slide O x w 0 g) : Short O x w g := by
  intro v
  rw [a,zero_mul,zero_smul,add_zero]

theorem step_null (O : Model K V) (x v : V) : step O x 0 v = 0 := by
  rw [step,smul_zero,O.B.zero_left,mul_zero,zero_smul,add_zero]

theorem Long.slide (a : Long O x t g) : Slide O x 0 t g := by
  intro v
  rw [a,step_null,add_zero]

theorem Slide.long (a : Slide O x 0 t g) : Long O x t g := by
  intro v
  rw [a,step_null,add_zero]

theorem zero_long (O : Model K V) (x : V) : Long O x 0 1 := by
  intro v
  rw [zero_mul,zero_smul,add_zero]
  rfl

theorem Slide.perp (a : Slide O x w t g) (b : O.B x z = 0) :
    g z = z + (twist O * O.B w z) • x := by
  rw [a,step,b,zero_smul,zero_add,mul_zero,zero_smul,add_zero]

theorem Slide.fixes (a : Slide O x w t g) (b : O.B x z = 0) (c : O.B w z = 0) :
    g z = z := by
  rw [a.perp b,c,mul_zero,zero_smul,add_zero]

theorem Slide.mul (a : Slide O x w t g) (b : Slide O x z d h)
    (s : Singular O x) (u : O.B x w = 0) (v : O.B x z = 0) :
    Slide O x (w+z) (t+d+twist O * O.B w z) (g*h) := by
  intro l
  change g (h l) = _
  have e : step O x z l = O.B x l • z + (twist O * O.B z l) • x := rfl
  rw [b,step_sum,e,map_add,map_add,map_add,map_smul,map_smul,map_smul,
    a.fixes s.1 (O.B.flip_zero u),a.perp v,a l,smul_add,smul_smul,add_mul,add_mul,
    mul_comm (O.B x l) (twist O * O.B w z),add_smul,add_smul]
  abel

theorem Short.mul (a : Short O x w g) (b : Short O x z h) (s : Singular O x)
    (u : O.B x w = 0) (v : O.B x z = 0) (m : O.B w z = 0) : Short O x (w+z) (g*h) := by
  have e := a.slide.mul b.slide s u v
  rw [m,mul_zero,zero_add,add_zero] at e
  exact e.short

theorem Short.swap (a : Short O x w g) : Short O w (twist O • x) g := by
  intro v
  rw [a,step,step,O.B.scale_left,O.twist,smul_smul,←mul_assoc]
  rw [show twist O * O.s.σ (twist O) = 1 by rw [show O.s.σ (twist O) = O.s.η from O.s.invol _,cancel]]
  rw [one_mul,mul_comm (O.B w v),add_comm (O.B x v • w)]

end QIso.Supplement.PolarPair
