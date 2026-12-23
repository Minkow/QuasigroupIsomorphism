import Quasigroup.DetectionSlides

/-! The surviving terms are separately additive. Three auxiliary
positions suffice over every characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

variable {E : Type j} [Ring E] {Z : Type l} [Ring Z]

namespace Slides
variable (L : Slides A B E) (C : E →+ E →+ Z) {a : A} {b : B} {u v s t : E}

def value (s t : E) (a : A) (b : B) :=
  C (L.d a) (L.e b) + C (L.h a b) L.j +
    C (L.h a b * s) (L.j*s) - C (L.h a b * t) (L.j*t)

theorem split_left (s t : E) (x y : A) (b : B) :
    L.value C s t (x+y) b = L.value C s t x b + L.value C s t y b := by
  simp only [value,map_add,AddMonoidHom.add_apply,add_mul]
  abel

theorem split_right (s t : E) (a : A) (x y : B) :
    L.value C s t a (x+y) = L.value C s t a x + L.value C s t a y := by
  simp only [value,map_add,AddMonoidHom.add_apply,add_mul]
  abel

def formula (s t : E) : A →+ B →+ Z :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (L.value C s t a) (L.split_right C s t a))
    (fun x y => AddMonoidHom.ext (L.split_left C s t x y))

theorem formula_eq (s t : E) (a : A) (b : B) :
    L.formula C s t a b = L.value C s t a b := rfl

theorem simple (s t : E) (zero : L.h a b = 0) :
    L.formula C s t a b = C (L.d a) (L.e b) := by
  simp only [formula_eq,value,zero,zero_mul,map_zero,AddMonoidHom.zero_apply,add_zero,sub_zero]

def Pre (g : E) (w : Z) := ∀ x y : E, C x y * w = C (x*g) (y*g)

variable {U V S T : Z} (test : L.Test a b u v s t)
include test

theorem raw (x : Pre C u U) (y : Pre C v V) :
    C L.i L.j * (U-1) * (V-1) =
      C (L.d a) (L.e b) + C (L.h a b) L.j + C (L.h a b) (L.e b) := by
  have r : C L.i L.j * (U-1) = C (L.d a) L.j := by
    rw [mul_sub,mul_one,x,test.from_u,test.fixes_j,map_add,AddMonoidHom.add_apply]
    abel
  rw [r,mul_sub,mul_one,y,test.twice,test.from_v]
  simp only [map_add,AddMonoidHom.add_apply]
  abel

end Slides

end QIso.Detection
