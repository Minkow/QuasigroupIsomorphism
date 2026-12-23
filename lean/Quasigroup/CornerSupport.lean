import Quasigroup.CornerAxes
import Mathlib.GroupTheory.Commutator.Basic

/-! Two-sided support is closed under products and inversion. Its
commutator test needs only that one factor preserves the projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I} {x y a b p q r : R} {m n : ℕ}


def Supported (p x : R) := (1-p)*x = 1-p ∧ x*(1-p) = 1-p

namespace Supported

theorem one (p : R) : Supported p 1 := by simp [Supported]

theorem mul (h : Supported p x) (k : Supported p y) : Supported p (x*y) := by
  constructor
  · rw [←mul_assoc,h.1,k.1]
  rw [mul_assoc,k.2,h.2]

theorem left (h : Supported p x) (e : a*p = 0) : a*x = a := by
  have f : a*(1-p) = a := by rw [mul_sub,mul_one,e,sub_zero]
  calc
    a*x = a*(1-p)*x := by rw [f]
    _ = a := by rw [mul_assoc,h.1,f]

theorem right (h : Supported p x) (e : p*a = 0) : x*a = a := by
  have f : (1-p)*a = a := by rw [sub_mul,one_mul,e,sub_zero]
  calc
    x*a = x*((1-p)*a) := by rw [f]
    _ = a := by rw [←mul_assoc,h.2,f]

theorem extend (h : Supported p x) (e : q*p = p) (f : p*q = p) : Supported q x :=
  ⟨h.left (by rw [sub_mul,one_mul,e,sub_self]),
   h.right (by rw [mul_sub,mul_one,f,sub_self])⟩

theorem inv (h : Supported p x) (l : x*y = 1) (r : y*x = 1) : Supported p y := by
  constructor
  · have e := congrArg (fun w => w*y) h.1
    simpa only [mul_assoc,l,mul_one] using e.symm
  have e := congrArg (fun w => y*w) h.2
  simpa only [←mul_assoc,r,one_mul] using e.symm

theorem conjugate (h : Supported p x) (e : Commute p y) (l : y*a = 1) (r : a*y = 1) :
    Supported p (y*x*a) := by
  have f : Commute (1-p) y := (Commute.one_left y).sub_left e
  have g := congrArg (fun v => a*v*a) f.eq
  dsimp only at g
  rw [←mul_assoc a y,r,one_mul,mul_assoc a,mul_assoc _ y,l,mul_one] at g
  constructor
  · rw [←mul_assoc,←mul_assoc,f.eq,mul_assoc y,h.1,←f.eq,mul_assoc,l,mul_one]
  rw [mul_assoc,g,←mul_assoc,mul_assoc y,h.2,←f.eq,mul_assoc,l,mul_one]

theorem commutator (ρ : C →* R) {s t : C} (h : Supported p (ρ s))
    (e : Commute p (ρ t)) : Supported p (ρ ⁅s,t⁆) := by
  have l (g : C) : ρ g*ρ g⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel,map_one]
  have r (g : C) : ρ g⁻¹*ρ g = 1 := by rw [←map_mul,inv_mul_cancel,map_one]
  rw [commutatorElement_def,map_mul,map_mul,map_mul,mul_assoc (ρ s),mul_assoc (ρ s)]
  exact h.mul ((h.inv (l s) (r s)).conjugate e (l t) (r t))

end Supported

end QIso.Corners
