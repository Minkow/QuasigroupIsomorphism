import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! A reflexive sesquilinear form in either characteristic. Its
symmetry scalar need not be normalized. We take the second argument
linear, so the rank-one formulas also apply to the unitary case. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

structure Form (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] where
  σ : K ≃+* K
  ε : K
  val : V → V → K
  add : ∀ x y z, val x (y+z) = val x y + val x z
  scale : ∀ a x y, val x (a • y) = a * val x y
  swap : ∀ x y, val y x = ε * σ (val x y)
  reg : ∀ x, (∀ y, val x y = 0) → x = 0

instance : CoeFun (Form K V) (fun _ => V → V → K) := ⟨Form.val⟩

namespace Form
variable (B : Form K V)

def right (x : V) : V →ₗ[K] K :=
  ⟨⟨B x,B.add x⟩,fun a y => B.scale a x y⟩

@[simp] theorem zero_right (x : V) : B x 0 = 0 := map_zero (B.right x)
@[simp] theorem zero_left (x : V) : B 0 x = 0 := by rw [B.swap,B.zero_right,map_zero,mul_zero]

theorem add_left (x y z : V) : B (x+y) z = B x z + B y z := by
  rw [B.swap z,B.add,map_add,mul_add,← B.swap,← B.swap]

theorem sub_right (x y z : V) : B x (y-z) = B x y - B x z := map_sub (B.right x) y z

theorem sub_left (x y z : V) : B (x-y) z = B x z - B y z := by
  rw [B.swap z,B.sub_right,map_sub,mul_sub,← B.swap,← B.swap]

theorem scale_left (a : K) (x y : V) : B (a • x) y = B.σ a * B x y := by
  rw [B.swap y,B.scale,map_mul,mul_left_comm,← B.swap]

theorem flip_zero {x y : V} (h : B x y = 0) : B y x = 0 := by
  rw [B.swap,h,map_zero,mul_zero]

theorem right_reg (x : V) (h : ∀ y, B y x = 0) : x = 0 :=
  B.reg x (fun y => B.flip_zero (h y))

def Alternating := ∀ x, B x x = 0
def outside (x : V) := ∃ y, B x y = 0 ∧ B y y ≠ 0

theorem skew (h : B.Alternating) (x y : V) : B y x = -B x y := by
  have e := h (x+y)
  rw [B.add_left,B.add,B.add,h,h,zero_add,add_zero] at e
  exact eq_neg_of_add_eq_zero_right e

def isometry (C : Form K W) (f : V ≃ₗ[K] W) :=
  ∀ x y, C (f x) (f y) = B x y

def iso : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | B.isometry B g}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh x y := (hg (h x) (h y)).trans (hh x y)
  inv_mem' {g} hg x y := by simpa using (hg (g.symm x) (g.symm y)).symm

end Form
end QIso.Sesqui
